import Dynamics.SixthSignalSquare
import Dynamics.PlusEvent

/-! # Reading local probability-one events from global and lower codes -/
open MeasureTheory ProbabilityTheory Filter
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Saturation.Inverse.Ordered.Axis
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 1700

variable {I : Type} {S : Scheme} {D : Layout S I}
  (a : Axis D) (B : Obj D) (i : D.support)
  {b : (B.val.base.L 1).X → ℕ → Bool}
  {u : (B.val.base.L 0).X → ℕ → Bool}

theorem read_profile
    (hb : FactorCode (B.val.base.L 1).μ (B.val.label 1) b)
    (hu : FactorCode (B.val.base.L 0).μ (B.val.base.L 0).H u)
    {g : (B.val.base.L 1).X → ENNReal} (mg : Measurable[a.localInfo B 0 i] g) :
    ∃ C : Set ((ℕ → Bool) × (ℕ → Bool)), MeasurableSet C ∧
      ∀ᵐ x ∂(B.val.base.L 1).μ, g x = 1 ↔ (b x,lower B i u x) ∈ C := by
  have hu' : FactorCode (B.val.base.L 1).μ
      ((B.val.base.L 0).H.comap (a.row B 0 i)) (lower B i u) := by
    unfold row
    rw [a.firstZero]
    exact hu.pull_code (B.val.base.preserve (D.last 0 i))
  have hs : MeasurableSet[a.localInfo B 0 i] {x | g x = 1} :=
    mg (measurableSet_singleton 1)
  exact hb.pair_event hu' hs

end Dynamics.JointRotation.Join.Saturation.Inverse.Ordered.Axis
