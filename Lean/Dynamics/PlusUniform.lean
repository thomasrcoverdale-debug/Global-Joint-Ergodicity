import Dynamics.SixthDiagonalSample

/-! # Uniform global codes across the faces at levels one and zero
The abstract diagram records which edges have the same global restriction.
For the concrete layout this is a definitional equality after freezing. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Saturation.Inverse.Ordered.Axis

variable {I : Type} {S : Scheme} {D : Layout S I} (B : Obj D)

theorem uniform_last {n : ℕ} {b : (B.val.base.L n).X → ℕ → Bool}
    (hb : FactorCode (B.val.base.L n).μ (B.val.label n) b)
    (same : ∀ j k : D.support, D.sameLabel (D.last n j) (D.last n k))
    (w : (B.val.base.L (n+1)).X) (j k : D.support) :
    b (B.val.base.face (D.last n j) w) = b (B.val.base.face (D.last n k) w) := by
  let f := B.val.base.face (D.last n j)
  let g := B.val.base.face (D.last n k)
  let t := b ⁻¹' {b (g w)}
  have mt : MeasurableSet[B.val.label n] t := hb.measurable (measurableSet_singleton _)
  have e : f ⁻¹' t = g ⁻¹' t := B.property.synchronize _ _ (same j k) _ mt
  change w ∈ f ⁻¹' t
  rw [e]
  rfl

theorem beta_uniform {b : (B.val.base.L 1).X → ℕ → Bool}
    (hb : FactorCode (B.val.base.L 1).μ (B.val.label 1) b)
    (same : ∀ j k : D.support, D.sameLabel (D.last 1 j) (D.last 1 k) := by intro j k; rfl) :
    ∀ᵐ w ∂(B.val.base.L 2).μ, ∀ j k : D.support, b (diagColumn B j w) = b (diagColumn B k w) :=
  ae_of_all _ (uniform_last B hb same)

theorem base_uniform {c : (B.val.base.L 0).X → ℕ → Bool}
    (hc : FactorCode (B.val.base.L 0).μ (B.val.label 0) c)
    (same : ∀ j k : D.support, D.sameLabel (D.last 0 j) (D.last 0 k) := by intro j k; rfl) :
    ∀ᵐ w ∂(B.val.base.L 1).μ, ∀ j k : D.support, c (slots B 0 w j) = c (slots B 0 w k) :=
  ae_of_all _ (uniform_last B hc same)

end Dynamics.JointRotation.Join.Saturation.Inverse.Ordered.Axis
