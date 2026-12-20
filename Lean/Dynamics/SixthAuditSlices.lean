import Dynamics.SixthAudit

/-! # Realizing a first-edge contraction as a matrix coefficient
For a stationary square only the identification of F on the first edge
enters the proof. The four original Hilbert spaces can be different. -/
open MeasureTheory Filter ContinuousLinearMap
open scoped InnerProduct ComplexConjugate Classical
noncomputable section
namespace Dynamics.JointRotation.Plane

variable {Ω H S : Type} [MeasurableSpace Ω] [MeasurableSpace S]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [MeasurableSpace H] [BorelSpace H]
  {ν : Measure Ω} {μ : Measure S} [IsProbabilityMeasure μ]
  {x : Ω → S}
local notation "⟪" x ", " y "⟫" => @inner ℂ _ _ x y

/-- Scalar coefficients of a measurable unitary family give actual
slices on the observed cell. -/
theorem lp_slices (hx : MeasurePreserving x ν μ)
    (A : S → H →L[ℂ] H) (am : ∀ v, Measurable fun t => A t v)
    (iso : ∀ t v, ‖A t v‖ = ‖v‖)
    (a v : H) {w : Lp ℂ 2 μ} (hw : ∀ᵐ ω ∂ν, cellValue w (x ω) = ⟪a,A (x ω) v⟫) :
    w ∈ slices ν (fun b ω => cellValue b (x ω)) (A ∘ x) := by
  let ψ (u : H) := fun t => ⟪a, A t u⟫
  have bd (u t) : ‖ψ u t‖ ≤ ‖a‖ * ‖u‖ :=
    (norm_inner_le_norm _ _).trans_eq (congrArg (‖a‖ * ·) (iso t u))
  have mem (u : H) : MemLp (ψ u) 2 μ :=
    MemLp.of_bound ((innerSL ℂ a).continuous.measurable.comp (am u)).aestronglyMeasurable
      (‖a‖ * ‖u‖) (ae_of_all _ (bd u))
  let L : H →ₗ[ℂ] Lp ℂ 2 μ :=
    { toFun := fun u => (mem u).toLp (ψ u)
      map_add' := by
        intro u v
        apply Lp.ext
        filter_upwards [(mem (u+v)).coeFn_toLp,(mem u).coeFn_toLp,(mem v).coeFn_toLp,
          Lp.coeFn_add ((mem u).toLp _) ((mem v).toLp _)] with t e h g k
        rw [e,k,Pi.add_apply,h,g]
        simp only [ψ,map_add,inner_add_right]
      map_smul' := by
        intro c u
        apply Lp.ext
        filter_upwards [(mem (c • u)).coeFn_toLp,(mem u).coeFn_toLp,
          Lp.coeFn_smul c ((mem u).toLp _)] with t e h k
        simp only [RingHom.id_apply]
        rw [e,k,Pi.smul_apply,h]
        simp only [ψ,map_smul,inner_smul_right,smul_eq_mul] }
  have eL (u) : L u =ᵐ[μ] ψ u := (mem u).coeFn_toLp
  let C := (measureUnivNNReal μ : ℝ) ^ (2 : ENNReal).toReal⁻¹ * ‖a‖
  have lb (u) : ‖L u‖ ≤ C * ‖u‖ := by
    unfold C
    rw [mul_assoc]
    apply Lp.norm_le_of_ae_bound (by positivity)
    filter_upwards [eL u] with t ht
    rw [ht]
    exact bd u t
  let M := L.mkContinuous C lb
  have eM (u) : ∀ᵐ ω ∂ν, cellValue (M u) (x ω) = ⟪a,A (x ω) u⟫ :=
    hx.quasiMeasurePreserving.ae_eq ((cellValue_ae (M u)).trans (eL u))
  refine ⟨a,M,v,(lp_cell_model hx).realizes.ext _ _ ?_,eM⟩
  filter_upwards [hw,eM v] with ω h h₁
  exact h.trans h₁.symm

variable {V J : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {F : S → V →L[ℂ] H}

set_option maxHeartbeats 600000 in
/-- Only the first operator identity from the rectangle is used.
The input set T can be the contractions of two unrestricted inputs.
The projected values are matrix coefficients of the restricted F. -/
theorem first_edge_span (hx : MeasurePreserving x ν μ)
    (A : S → H →L[ℂ] H) (am : ∀ v, Measurable fun t => A t v)
    (iso : ∀ t v, ‖A t v‖ = ‖v‖)
    (B : V → H) (eq : ∀ᵐ ω ∂ν, ∀ v, A (x ω) (B v) = F (x ω) v)
    (P : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (T : Set (Lp ℂ 2 μ))
    (idem : P ∘L P = P) (ran : ∀ w, P w ∈ lineSpan T)
    (proj : ∀ w ∈ T, ∃ (a : H) (v : V), ∀ᵐ ω ∂ν,
      cellValue (P w) (x ω) = ⟪a,F (x ω) v⟫) :
    ∀ u, P u ∈ lineSpan (slices ν (fun w ω => cellValue w (x ω)) (A ∘ x)) := by
  intro u
  have gen : ∀ w ∈ T, P w ∈ lineSpan (slices ν (fun w ω => cellValue w (x ω)) (A ∘ x)) := by
    intro w hw
    obtain ⟨a,v,hv⟩ := proj w hw
    apply Submodule.le_orthogonal_orthogonal
    apply Submodule.subset_span
    apply lp_slices hx A am iso a (B v)
    filter_upwards [hv,eq] with ω h₁ h₂
    rw [h₁,h₂]
  have he := image_lines P gen (ran u)
  rw [← comp_apply,idem] at he
  exact he

end Dynamics.JointRotation.Plane
