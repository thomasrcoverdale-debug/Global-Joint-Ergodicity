import Dynamics.SevenOrbitLevel
import Dynamics.PlusWitness

/-! # The actual single-law time transformations at retained positions -/
open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join
open Plane.Shared Saturation Saturation.Inverse Saturation.Inverse.Ordered Ordered Ordered.Regression
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 2200
attribute [local instance high] Ordered.labelMeas Ordered.labelBorel Ordered.labelCompact Ordered.labelMetric
variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X}
  [IsProbabilityMeasure μ] {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ}
open Diagonal Saturation.Inverse.Relative
namespace Single.Failure
variable {moving : Set ι}
variable {o : Failure μ U ρ moving} [CompactSpace (Metric.closedBall (0:ℂ) o.R)]
  (A : Data μ U ρ (encode U o.hb) o.u o.s)
  (B : Obj A.layout)

def retainedShift (j : o.s) (n : ℤ) : (B.val.base.L 0).X ≃ᵐ (B.val.base.L 0).X :=
  timeEquiv B 0 ((generator U (o.input j)) ^ n)

theorem retainedShift_zero (j : o.s) (y : (B.val.base.L 0).X) :
    retainedShift A B j 0 y = y := by
  unfold retainedShift
  rw [zpow_zero]
  exact timeArrow_one B 0 y

theorem retainedShift_layout (p : Times ι) (j : o.s) (y : (B.val.base.L 0).X) :
    retainedShift A B j (p (o.input j)) y = A.translateZero B (p,p) j y := by
  unfold Data.translateZero
  rw [move_input (o := o)]
  rfl

theorem retainedShift_mark (chosen : A.chosen = o.i) (j : o.s) (hj : j.val = Sum.inl o.i)
    (n : ℕ) (y : (B.val.base.L 0).X) :
    retainedShift A B j n y = A.timeZero B n y := by
  have h : o.input j = o.i := Sum.inl_injective ((input_eq j).symm.trans hj)
  unfold retainedShift Data.timeZero
  rw [zpow_natCast,h,chosen]
  rfl

end Single.Failure
end Dynamics.JointRotation.Join
