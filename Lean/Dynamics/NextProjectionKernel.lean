import Dynamics.JRotationBM
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-!
# Localizing the orthogonal complement of a measurable line

A line carries all bounded measurable coefficients on its domain.
Orthogonality to this one submodule is exactly vanishing of the fibre
coefficient a.e. No closure under products of different lines is used.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped Classical InnerProductSpace ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation.Join

set_option synthInstance.maxSize 768
set_option maxHeartbeats 550000

variable {Y U : Type} [MeasurableSpace Y] [MeasurableSpace U]
  {η : Measure Y} {ν : Measure U} {κ : Kernel U Y} {u : Y → U}
  {χ f : Y → ℂ}

theorem fibre_transfer (decomp : η = κ ∘ₘ ν) {P : Y → Prop} (h : ∀ᵐ y ∂η, P y) :
    ∀ᵐ t ∂ν, ∀ᵐ y ∂κ t, P y := by
  rw [decomp] at h
  exact Measure.ae_ae_of_ae_comp h

theorem fibre_integral (decomp : η = κ ∘ₘ ν) (hf : Integrable f η) :
    ∫ y, f y ∂η = ∫ t, ∫ y, f y ∂κ t ∂ν := by
  rw [decomp,Measure.comp_eq_comp_const_apply] at hf ⊢
  exact Kernel.integral_comp hf

theorem fibre_integrable (decomp : η = κ ∘ₘ ν) (hf : Integrable f η) :
    Integrable (fun t => ∫ y, f y ∂κ t) ν := by
  rw [decomp,Measure.comp_eq_comp_const_apply] at hf
  exact hf.integral_comp

/-- Bounded coefficient functions suffice as tests. Their span need
not yet be closed. -/
def lineSpace (η : Measure Y) (u : Y → U) (χ : Y → ℂ) : Submodule ℂ (Lp ℂ 2 η) where
  carrier := {p | ∃ c : U → ℂ, BM c ∧ ⇑p =ᵐ[η] fun y => c (u y) * χ y}
  zero_mem' := by
    refine ⟨fun _ => 0,⟨measurable_const,0,le_rfl,fun _ => by simp⟩,?_⟩
    simpa using Lp.coeFn_zero ℂ 2 η
  add_mem' := by
    rintro p q ⟨a,ha,ea⟩ ⟨b,hb,eb⟩
    refine ⟨a+b,ha.add hb,?_⟩
    filter_upwards [Lp.coeFn_add p q,ea,eb] with y h h₁ h₂
    rw [h,Pi.add_apply,h₁,h₂,Pi.add_apply,add_mul]
  smul_mem' := by
    rintro z p ⟨a,⟨ha,C,hC,hb⟩,ea⟩
    refine ⟨fun t => z * a t,⟨measurable_const.mul ha,‖z‖*C,
      mul_nonneg (norm_nonneg _) hC,fun t => ?_⟩,?_⟩
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)
    filter_upwards [Lp.coeFn_smul z p,ea] with y h h'
    rw [h,Pi.smul_apply,smul_eq_mul,h',mul_assoc]

theorem bm_coefficient_product (hu : Measurable u) (hχ : BM χ) {c : U → ℂ} (hc : BM c) :
    BM (fun y => c (u y) * χ y) := by
  obtain ⟨h,C,hC,hb⟩ := hc
  obtain ⟨h',D,hD,hb'⟩ := hχ
  refine ⟨(h.comp hu).mul h',C*D,mul_nonneg hC hD,fun y => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (hb _) (hb' _) (norm_nonneg _) hC

variable [IsProbabilityMeasure η]

private theorem line_test_mem (hu : Measurable u) (hχ : BM χ) {c : U → ℂ} (hc : BM c) :
    MemLp (fun y => c (u y) * χ y) 2 η := by
  obtain ⟨h,C,_,hb⟩ := bm_coefficient_product hu hχ hc
  exact MemLp.of_bound h.aestronglyMeasurable C (ae_of_all η hb)

omit [IsProbabilityMeasure η] in
theorem line_pairing (decomp : η = κ ∘ₘ ν) (read : ∀ᵐ t ∂ν, ∀ᵐ y ∂κ t, u y = t)
    {p v : Lp ℂ 2 η} {c : U → ℂ} (ep : ⇑p =ᵐ[η] fun y => c (u y) * χ y)
    (ev : ⇑v =ᵐ[η] f) :
    ⟪p,v⟫_ℂ = ∫ t, conj (c t) * (∫ y, ⟪χ y,f y⟫_ℂ ∂κ t) ∂ν := by
  rw [L2.inner_def,fibre_integral decomp (L2.integrable_inner (𝕜 := ℂ) p v)]
  apply integral_congr_ae
  filter_upwards [read,fibre_transfer decomp ep,fibre_transfer decomp ev] with t ht hp hv
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ht,hp,hv] with y h e e'
  rw [e,e',h,RCLike.inner_apply,RCLike.inner_apply,map_mul]
  ring

theorem orthogonal_line_iff (decomp : η = κ ∘ₘ ν) (hu : Measurable u)
    (read : ∀ᵐ t ∂ν, ∀ᵐ y ∂κ t, u y = t) (hχ : BM χ)
    {v : Lp ℂ 2 η} (ev : ⇑v =ᵐ[η] f) :
    v ∈ (lineSpace η u χ)ᗮ ↔ ∀ᵐ t ∂ν, (∫ y, ⟪χ y,f y⟫_ℂ ∂κ t) = 0 := by
  rw [Submodule.mem_orthogonal]
  constructor
  · intro hv
    have h₂ : MemLp χ 2 η := by
      obtain ⟨h,C,_,hb⟩ := hχ
      exact MemLp.of_bound h.aestronglyMeasurable C (ae_of_all η hb)
    have hi : Integrable (fun y => ⟪χ y,f y⟫_ℂ) η := by
      refine (L2.integrable_inner (𝕜 := ℂ) (h₂.toLp χ) v).congr ?_
      filter_upwards [h₂.coeFn_toLp,ev] with y h h'
      rw [h,h']
    apply (fibre_integrable decomp hi).ae_eq_zero_of_forall_setIntegral_eq_zero
    intro s hs _
    let c := s.indicator (fun _ => (1 : ℂ))
    have hc : BM c := by
      refine ⟨measurable_const.indicator hs,1,zero_le_one,fun t => ?_⟩
      by_cases h : t ∈ s <;> simp [c,h]
    have hm := line_test_mem (η := η) hu hχ hc
    let p := hm.toLp _
    have ep : ⇑p =ᵐ[η] fun y => c (u y) * χ y := hm.coeFn_toLp
    have eq := (line_pairing decomp read ep ev).symm.trans (hv p ⟨c,hc,ep⟩)
    refine Eq.trans ?_ eq
    rw [← integral_indicator hs]
    apply integral_congr_ae
    filter_upwards with t
    by_cases h : t ∈ s <;> simp [c,h]
  · intro h p hp
    obtain ⟨c,_,ep⟩ := hp
    rw [line_pairing decomp read ep ev]
    exact integral_eq_zero_of_ae (h.mono fun t ht => by simp only [ht,mul_zero,Pi.zero_apply])

end Dynamics.JointRotation.Join
