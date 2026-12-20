import Dynamics.AdvanceMarkedProjection
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Dynamics.AdvanceProjection

-- Source module Dynamics.AdvanceMarkedConditional
section
/-!
Identifying the residual in the original-factor argument with a genuine
conditional expectation. The hypothesis about the field concerns vectors
in the closed span, without a convergence or product-integral assumption.
-/

open Filter MeasureTheory Topology
open scoped Classical InnerProductSpace
noncomputable section
namespace Dynamics.JointRotation.Join

variable {K Y I B : Type} {m : MeasurableSpace K} [m₀ : MeasurableSpace K] [MeasurableSpace Y]
  {μ : Measure K} [IsProbabilityMeasure μ]
  {η : Measure Y} {x : Y → K} {f g : K → ℂ}

omit [IsProbabilityMeasure μ] in
/-- A base-measurable lift has an L² representative on the base itself. -/
theorem FromBase.lift {r : Lp ℂ 2 η} (hr : FromBase x r)
    (hx : MeasurePreserving x η μ) :
    ∃ v : Lp ℂ 2 μ, Lp.compMeasurePreserving x hx v = r := by
  obtain ⟨F,hF,he⟩ := hr
  have hm : MemLp F 2 μ := by
    rw [← hx.map_eq]
    exact (memLp_map_measure_iff hF.aestronglyMeasurable hx.measurable.aemeasurable).mpr
      (MemLp.ae_eq he (Lp.memLp r))
  refine ⟨hm.toLp F,?_⟩
  apply Lp.ext
  exact (Lp.coeFn_compMeasurePreserving _ hx).trans
    ((hx.quasiMeasurePreserving.ae_eq hm.coeFn_toLp).trans he.symm)

/-- Identification of the base factor with the intersection of the
lifted L² subspace and the closed space of the active lines. -/
def IsActiveField (hx : MeasurePreserving x η μ) (m : MeasurableSpace K)
    (W : Submodule ℂ (Lp ℂ 2 η)) : Prop :=
  letI : MeasurableSpace K := m₀
  ∀ v : Lp ℂ 2 μ, Lp.compMeasurePreserving x hx v ∈ W.topologicalClosure ↔
    AEStronglyMeasurable[m] v μ

/-- Projecting in the base field is enough for the residual orthogonality
used by the lifted conditioning argument. -/
theorem IsActiveField.residual {hx : MeasurePreserving x η μ}
    {W : Submodule ℂ (Lp ℂ 2 η)} (h : IsActiveField hx m W)
    (hm : m ≤ m₀) (hf : MemLp f 2 μ) (hg : g =ᵐ[μ] μ[f|m]) :
    BaseResidual x W f g := by
  let F := hf.toLp f
  let G : Lp ℂ 2 μ := condExpL2 ℂ ℂ hm F
  let L : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 η := Lp.compMeasurePreservingₗᵢ ℂ x hx
  have hG : ⇑G =ᵐ[μ] g := (hf.condExpL2_ae_eq_condExp (𝕜 := ℂ) hm).trans hg.symm
  refine ⟨L (F-G),?_,?_⟩
  · have he : ⇑(F-G) =ᵐ[μ] (fun z => f z - g z) := by
      filter_upwards [Lp.coeFn_sub F G,hf.coeFn_toLp,hG] with z hz hF hG'
      change F z = f z at hF
      rw [hz,Pi.sub_apply,hF,hG']
    exact (Lp.coeFn_compMeasurePreserving (F-G) hx).trans (hx.quasiMeasurePreserving.ae_eq he)
  · intro r hr hb
    obtain ⟨v,rfl⟩ := hb.lift hx
    change ⟪L v,L (F-G)⟫_ℂ = 0
    rw [L.inner_map_map,inner_eq_zero_symm,inner_sub_left]
    exact sub_eq_zero.mpr (inner_condExpL2_eq_inner_fun (𝕜 := ℂ) hm F v
      ((h v).mp hr)).symm

/-- Orthogonal expansion of the lift of an actual conditional expectation. -/
theorem IsActiveField.profileSpan {hx : MeasurePreserving x η μ}
    {V : I → Submodule ℂ (Lp ℂ 2 η)} {P : I → Set B} {b : B}
    (h : IsActiveField hx m (activeSpan V P b))
    (hm : m ≤ m₀) (hf : MemLp f 2 μ) (hg : g =ᵐ[μ] μ[f|m])
    (orth : ∀ i j, i ≠ j → ∀ y ∈ V i, ∀ z ∈ V j, ⟪y,z⟫_ℂ = 0)
    {ψ : I → Y → ℂ}
    (proj : ∀ i, b ∈ P i → ∃ p : Lp ℂ 2 η, p ∈ V i ∧
      (∀ v ∈ V i, (∫ y, ⟪v y,g (x y) - ψ i y⟫_ℂ ∂η) = 0) ∧ ⇑p =ᵐ[η] ψ i) :
    ProfileSpan η P b (g ∘ x) ψ := by
  let G : Lp ℂ 2 μ := condExpL2 ℂ ℂ hm (hf.toLp _)
  have hG : ⇑G =ᵐ[μ] g := (hf.condExpL2_ae_eq_condExp (𝕜 := ℂ) hm).trans hg.symm
  let X := Lp.compMeasurePreserving x hx G
  have he : ⇑X =ᵐ[η] g ∘ x := (Lp.coeFn_compMeasurePreserving G hx).trans
    (hx.quasiMeasurePreserving.ae_eq hG)
  have hmG : AEStronglyMeasurable[m] G μ :=
    stronglyMeasurable_condExp.aestronglyMeasurable.congr (hG.trans hg).symm
  have hs : ProfileSpan η P b (g ∘ x) ψ := by
    refine ⟨X,V,he,orth,(h G).mpr hmG,?_⟩
    intro i hi
    obtain ⟨p,hp,h0,heq⟩ := proj i hi
    refine ⟨p,hp,(Submodule.mem_orthogonal _ _).mpr ?_,heq⟩
    intro v hv
    rw [L2.inner_def]
    refine Eq.trans (integral_congr_ae ?_) (h0 v hv)
    filter_upwards [Lp.coeFn_sub X p,he,heq] with y hy hy' hy''
    rw [hy,Pi.sub_apply,hy',hy'']
    rfl
  exact hs

/-- Projection onto the original field produces the required truncations
by actual profile projections. ψ is a bounded representative of each
orthogonal projection. -/
theorem IsActiveField.approx {hx : MeasurePreserving x η μ}
    [IsProbabilityMeasure η] {V : I → Submodule ℂ (Lp ℂ 2 η)} {P : I → Set B} {b : B}
    (h : IsActiveField hx m (activeSpan V P b))
    (hm : m ≤ m₀) (hf : MemLp f 2 μ) (hg : g =ᵐ[μ] μ[f|m])
    (orth : ∀ i j, i ≠ j → ∀ y ∈ V i, ∀ z ∈ V j, ⟪y,z⟫_ℂ = 0)
    {ψ : I → Y → ℂ} (hψ : ∀ i, BM (ψ i))
    (proj : ∀ i, b ∈ P i → ∃ p : Lp ℂ 2 η, p ∈ V i ∧
      (∀ v ∈ V i, (∫ y, ⟪v y,g (x y) - ψ i y⟫_ℂ ∂η) = 0) ∧ ⇑p =ᵐ[η] ψ i) :
    SlotApprox η (fun F => ∃ s : Finset I, (∀ i ∈ s, b ∈ P i) ∧
      F = fun y => ∑ i ∈ s, ψ i y) (g ∘ x) := by
  exact (h.profileSpan hm hf hg orth proj).slotApprox hψ

end Dynamics.JointRotation.Join
end
end

-- Source module Dynamics.AdvanceMarkedProjected
section
/-! A nonzero individual law admits bounded projected tests and
an expansion in the active summands under the extension identities. -/

open Filter MeasureTheory
open scoped Classical InnerProductSpace
noncomputable section
namespace Dynamics.JointRotation.Join

set_option synthInstance.maxSize 768
set_option maxHeartbeats 550000

variable {K Y I J B : Type} {m : MeasurableSpace K} [m₀ : MeasurableSpace K] [MeasurableSpace Y]
  {μ : Measure K} [IsProbabilityMeasure μ]
  {η : Measure Y} {x : Y → K} [Fintype I]
  {γ : ProbabilityMeasure (I → Y)} {k : ProbabilityMeasure (I → K)}

/-- A pointwise bounded measurable version of the conditional expectation. -/
theorem bounded_condExp (hm : m ≤ m₀) {f : K → ℂ} (hf : BM f) :
    ∃ g, BM g ∧ g =ᵐ[μ] μ[f|m] := by
  obtain ⟨hf,C,hC,hb⟩ := hf
  let D : ℝ := C+1
  have hD : 0 < D := by unfold D; linarith
  have hb' : ∀ x, ‖(D⁻¹ • f) x‖ ≤ 1 := by
    intro x
    rw [Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hD),
      inv_mul_le_iff₀ hD,mul_one]
    exact (hb x).trans (le_add_of_nonneg_right zero_le_one)
  have hm' : Measurable (fun z => D⁻¹ • f z) := hf.const_smul D⁻¹
  have h := Diagonal.cond_unit (μ := μ) hm (f := D⁻¹ • f) hm' hb'
  let g := μ[f|m]
  have hmg : Measurable g := (stronglyMeasurable_condExp.mono hm).measurable
  have hbg : ∀ᵐ x ∂μ, ‖g x‖ ≤ D := by
    filter_upwards [h,condExp_smul (μ := μ) D⁻¹ f m] with x hx he
    rw [he,Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hD),
      inv_mul_le_iff₀ hD,mul_one] at hx
    exact hx
  refine ⟨fun x => if ‖g x‖ ≤ D then g x else 0,
    ⟨Measurable.ite (measurableSet_le hmg.norm measurable_const) hmg measurable_const,
      D,hD.le,fun x => ?_⟩,?_⟩
  · change ‖if ‖g x‖ ≤ D then g x else 0‖ ≤ D
    split
    · assumption
    simpa using hD.le
  filter_upwards [hbg] with x hx
  exact if_pos hx

/-- The extension hypotheses are tested only on a single law. There is
no assumption about the projected tensor or the quality of truncations. -/
theorem projected_profiles (hx : MeasurePreserving x η μ)
    {V : I → J → Submodule ℂ (Lp ℂ 2 η)} {P : J → Set B} {b : B}
    (hT : SlotIdentity γ η x)
    (ha : ActiveResponse γ x (fun i => activeSpan (V i) P b))
    (hs : Sides η γ) (lift : MeasurePreserving (fun y i => x (y i))
      (γ : Measure (I → Y)) k.toMeasure)
    {M : I → MeasurableSpace K} (hm : ∀ i, M i ≤ m₀)
    (field : ∀ i, IsActiveField hx (M i) (activeSpan (V i) P b))
    (orth : ∀ i j l, j ≠ l → ∀ y ∈ V i j, ∀ z ∈ V i l, ⟪y,z⟫_ℂ = 0)
    {f : I → K → ℂ} (hf : ∀ i, BM (f i)) (hn : tensorValue f k ≠ 0)
    {ψ : I → J → Y → ℂ}
    (proj : ∀ i j, b ∈ P j → ∃ p : Lp ℂ 2 η, p ∈ V i j ∧
      (∀ v ∈ V i j, (∫ y, ⟪v y,(μ[f i|M i]) (x y) - ψ i j y⟫_ℂ ∂η) = 0) ∧
      ⇑p =ᵐ[η] ψ i j) :
    ∃ g : I → K → ℂ, (∀ i, BM (g i)) ∧ (∀ i, g i =ᵐ[μ] μ[f i|M i]) ∧
      tensorValue g k ≠ 0 ∧ ∀ i, ProfileSpan η P b (g i ∘ x) (ψ i) := by
  choose g hg he using fun i => bounded_condExp (μ := μ) (hm i) (hf i)
  have mem (i : I) : MemLp (f i) 2 μ := by
    obtain ⟨h,C,_,hb⟩ := hf i
    exact MemLp.of_bound h.aestronglyMeasurable C (ae_of_all μ hb)
  have eq := projection_identity hT ha hs lift hf hg
    (fun i => (field i).residual (hm i) (mem i) (he i))
  refine ⟨g,hg,he,eq.trans_ne hn,fun i =>
    (field i).profileSpan (hm i) (mem i) (he i) (orth i) ?_⟩
  intro j hj
  obtain ⟨p,hp,heq,hψ⟩ := proj i j hj
  refine ⟨p,hp,fun v hv => ?_,hψ⟩
  refine Eq.trans (integral_congr_ae ?_) (heq v hv)
  filter_upwards [hx.quasiMeasurePreserving.ae_eq (he i)] with y hy
  exact congrArg (fun z => ⟪v y,z - ψ i j y⟫_ℂ) hy

end Dynamics.JointRotation.Join
end
end
