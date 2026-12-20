import Dynamics.SixthAuditDrop

/-! # Reordering the two inputs of a conditional product -/
open MeasureTheory ProbabilityTheory Filter ContinuousLinearMap
open scoped InnerProduct InnerProductSpace ComplexConjugate Classical
noncomputable section
namespace Dynamics.JointRotation.Plane.Shared.Edge
set_option synthInstance.maxSize 1536

variable {Ω I X Y : Type} [MeasurableSpace Ω] [MeasurableSpace I] [MeasurableSpace X]
  [MeasurableSpace Y] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {α : Measure X} {β : Measure Y} {δ : Measure I}
  [IsProbabilityMeasure α] [IsProbabilityMeasure β] [IsProbabilityMeasure δ]
  {x : Ω → X} {y : Ω → Y} {i : Ω → I} (F : Edge I α β)
  (hx : MeasurePreserving x μ α) (hi : MeasurePreserving i μ δ)
  (hy : MeasurePreserving y μ β)
  (law : μ.map (fun z => (i z,x z,y z)) = μ.map i ⊗ₘ F.law)
  (ind : μ.map (fun z => (i z,y z)) = δ.prod β)

include hx hi hy law ind in
theorem drop_first [SecondCountableTopology (Lp ℂ 2 β)]
    (M : Lp ℂ 2 β →L[ℂ] Lp ℂ 2 δ →L[ℂ] Lp ℂ 2 α)
    (test : ∀ f g w, ⟪w,M f g⟫_ℂ =
      ∫ ω, conj (cellValue w (x ω)) * (cellValue f (y ω) * cellValue g (i ω)) ∂μ)
    (f : Lp ℂ 2 β) (g : Lp ℂ 2 δ) :
    M (active (μ.map i) (fun t => (F.op t)†) f) g = M f g := by
  symm
  refine F.transfer_first hx hi hy law ind M test (ContinuousLinearMap.id ℂ _)
    (active (μ.map i) (fun t => (F.op t)†)) ?_ ?_ f g
  · simp
  have sp := spans_active (μ.map i) (fun t => (F.op t)†)
  have fix := sp.fixes
  rw [hi.map_eq] at fix
  filter_upwards [fix] with t ht
  have e := congrArg (fun T => T†) ht
  simp only [adjoint_comp,adjoint_adjoint] at e
  have sym := sp.symm
  rw [hi.map_eq] at sym
  rw [sym] at e
  rw [hi.map_eq,e]
  rfl

end Dynamics.JointRotation.Plane.Shared.Edge
