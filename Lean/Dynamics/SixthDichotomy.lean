import Dynamics.FifthTransportProfile

/-! # The other projection fixes a common line and kills all remaining exact lines

The exact lists here contain every phase of a generator. Distinct vectors
need not be orthogonal. The test for membership is stated up to phase.
The common span is sufficient, since pairing a row generator with PQv
gives its pairing with Qv. -/
open MeasureTheory ProbabilityTheory Filter Finset ContinuousLinearMap
open scoped Classical InnerProductSpace InnerProduct ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation.Join
open Plane
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 1300000

variable {I J K : Type} [Fintype I] [Fintype J] [MeasurableSpace K]
    {ρ : Measure (I → K)} {σ : Measure (J → K)} {ν : Measure K}
    {η : I → Measure K} {θ : J → Measure K} {i : I} {j : J}

theorem slotExact_of_appears {v : Lp ℂ 2 ν} (h : Appears ρ i ν ⇑v) :
    v ∈ slotExact ρ ν i := by
  obtain ⟨a,⟨ma,ua,c,hc,ea⟩,z,hz,ev⟩ := h
  refine ⟨fun x => z * a i x,ev,measurable_const.mul (ma i),
    fun x => by simp [norm_mul,hz,ua],
    fun l x => conj (a l.val x),z*c,
    fun l => Complex.continuous_conj.measurable.comp (ma l.val),
    fun l x => by simp [ua],by simp [norm_mul,hz,hc],?_⟩
  filter_upwards [ea] with y hy
  let w := ∏ l : {l : I // l ≠ i}, a l.val (y l.val)
  have hw : ‖w‖ = 1 := by simp [w,norm_prod,ua]
  have em : a i (y i) * w = c := by
    rw [← hy,← mul_prod_erase _ _ (mem_univ i),prod_subtype (p := fun l => l ≠ i) _ (by simp)]
  change z * a i (y i) = z*c * ∏ l : {l : I // l ≠ i}, conj (a l.val (y l.val))
  rw [← map_prod,← em,mul_assoc z,mul_assoc (a i _),Complex.mul_conj,
    Complex.normSq_eq_norm_sq,hw]
  norm_num

theorem slotExact_appears {v : Lp ℂ 2 ν} (hv : v ∈ slotExact ρ ν i) :
    Appears ρ i ν ⇑v := by
  obtain ⟨a,ha,e⟩ := slotExact_product hv
  exact ⟨a,ha,LineEq.of_ae e⟩

theorem Appears.congr {f g : K → ℂ} (h : Appears ρ i ν f) (e : LineEq ν f g) :
    Appears ρ i ν g := by
  obtain ⟨a,ha,k⟩ := h
  exact ⟨a,ha,e.symm.trans k⟩

variable [IsProbabilityMeasure ρ] [∀ k, IsProbabilityMeasure (η k)]
    (hk : 3 ≤ Fintype.card I)
    (marg : ∀ k, MeasurePreserving (fun y : I → K => y k) ρ (η k))
    (proper : ∀ s : Finset I, s ≠ univ →
      ρ.map (fun y => fun k : s => y k.val) = Measure.pi (fun k : s => η k.val))
    (row : MeasurePreserving (fun y => y i) ρ ν)
    (col : MeasurePreserving (fun y => y j) σ ν)
    (shared : GroupedCommon (Set.range fun v => slotActive ρ ν i (slotActive σ ν j v))
      (slotExact ρ ν i) (slotExact σ ν j))

include hk marg proper row col shared in
theorem slotExact_dichotomy (v : Lp ℂ 2 ν) (hv : v ∈ slotExact ρ ν i) :
    (Appears σ j ν ⇑v ∧ slotActive σ ν j v = v) ∨
    (¬ Appears σ j ν ⇑v ∧ slotActive σ ν j v = 0) := by
  by_cases occurs : Appears σ j ν ⇑v
  · exact Or.inl ⟨occurs,slotActive_exact col v (slotExact_of_appears occurs)⟩
  refine Or.inr ⟨occurs,?_⟩
  let T := slotExact ρ ν i ∩ slotExact σ ν j
  have orth (u : Lp ℂ 2 ν) (hu : u ∈ T) : ⟪v,u⟫_ℂ = 0 := by
    obtain ⟨a,ha,ev⟩ := slotExact_product hv
    obtain ⟨b,hb,eu⟩ := slotExact_product hu.1
    have e : η i = ν := (marg i).map_eq.symm.trans row.map_eq
    rcases ha.partners hb hk marg proper with h|h
    · have zero := h i
      rw [e] at zero
      rw [L2.inner_def]
      refine Eq.trans ?_ zero
      apply integral_congr_ae
      filter_upwards [ev,eu] with x ex ey
      rw [ex,ey]
    · have line : LineEq (η i) (b i) (a i) := h i
      rw [e] at line
      exact (occurs ((slotExact_appears hu.2).congr
        ((LineEq.of_ae eu).trans (line.trans (LineEq.of_ae ev.symm))))).elim
  have perp : v ∈ (Submodule.span ℂ T)ᗮ := by
    rw [Submodule.mem_orthogonal']
    intro u hu
    induction hu using Submodule.span_induction with
    | mem u hu => exact orth u hu
    | zero => exact inner_zero_right _
    | add _ _ _ _ ha hb => rw [inner_add_right,ha,hb,zero_add]
    | smul _ _ _ hh => rw [inner_smul_right,hh,mul_zero]
  have main : slotActive ρ ν i (slotActive σ ν j v) ∈ lineSpan T :=
    shared.span _ ⟨v,rfl⟩
  have he : ⟪v,slotActive ρ ν i (slotActive σ ν j v)⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal _ _).mp main v perp
  rw [← adjoint_inner_left,(slotActive_projection row).1,slotActive_exact row v hv] at he
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [← adjoint_inner_left,(slotActive_projection col).1,← comp_apply,
    (slotActive_projection col).2]
  exact inner_eq_zero_symm.mp he

end Dynamics.JointRotation.Join
