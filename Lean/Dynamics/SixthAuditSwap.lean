import Dynamics.SixthAuditTransfer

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
theorem transfer_first
    (M : Lp ℂ 2 β →L[ℂ] Lp ℂ 2 δ →L[ℂ] Lp ℂ 2 α)
    (test : ∀ f g w, ⟪w,M f g⟫_ℂ =
      ∫ ω, conj (cellValue w (x ω)) * (cellValue f (y ω) * cellValue g (i ω)) ∂μ)
    (P : Lp ℂ 2 α →L[ℂ] Lp ℂ 2 α) (Q : Lp ℂ 2 β →L[ℂ] Lp ℂ 2 β)
    (self : P† = P)
    (eq : ∀ᵐ t ∂δ, P ∘L F.op t = F.op t ∘L Q) :
    ∀ f g, P (M f g) = M (Q f) g := by
  intro f g
  refine F.transfer hx hi hy law ind M.flip ?_ P Q self eq g f
  intro a b w
  rw [flip_apply,test]
  exact integral_congr_ae (ae_of_all _ fun _ => congrArg _ (mul_comm _ _))

end Dynamics.JointRotation.Plane.Shared.Edge
