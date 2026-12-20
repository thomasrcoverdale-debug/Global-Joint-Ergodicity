import Dynamics.SixthLatticeConditional

open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join
open Plane.Shared Saturation Saturation.Inverse Saturation.Inverse.Ordered Ordered Ordered.Regression
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1536
attribute [local instance high] Ordered.labelMeas Ordered.labelBorel Ordered.labelCompact Ordered.labelMetric
variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X}
  [IsProbabilityMeasure μ] {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ}
open Finset

namespace Single
namespace Failure
variable {moving : Set ι} {o : Failure μ U ρ moving}

/-- Each retained slot reads one original coordinate, injectively. -/
def input (o : Failure μ U ρ moving) : o.s ↪ ι where
  toFun j := (mem_first (o.sub j.property)).choose
  inj' := by
    intro j k h
    apply Subtype.ext
    exact (mem_first (o.sub j.property)).choose_spec.trans
      ((congrArg Sum.inl h).trans (mem_first (o.sub k.property)).choose_spec.symm)

theorem input_eq (j : o.s) : j.val = Sum.inl (o.input j) :=
  (mem_first (o.sub j.property)).choose_spec

theorem move_input (p : PairTimes ι) (j : o.s) :
    move U p j.val = generator U (o.input j) ^ p.1 (o.input j) := by
  rw [input_eq j]
  rfl

variable [CompactSpace (Metric.closedBall (0:ℂ) o.R)]
  (A : Data μ U ρ (encode U o.hb) o.u o.s)
  (B : Obj A.layout)


theorem original_single (extn : Nonempty (Map A.raw B.val))
    {Good : (B.val.base.L 1).X → Prop} (hg : ∀ᵐ w ∂(B.val.base.L 1).μ, Good w)
    {J : Type} [Countable J] (P : J → Set (B.val.base.L 1).X) (hP : ∀ j, MeasurableSet (P j)) :
    ∃ w, Good w ∧ GoodGlobal A B w ∧
      tensorValue (fun j : o.s => sensor j.val) (keep o.s (globalPoint A B w)) ≠ 0 ∧
      RobustProfiles (baseFibre A B w) P w ∧
      Joint.Strip.Positive (fun n => Joint.Strip.mean (ρ n)
        (fun p => ‖∫ y, ∏ i : o.s, sensor i.val (A.originalZero B (A.translateZero B (p,p) i y)) ∂A.bottom B w‖)) := by
  haveI : Nonempty X := ⟨(ae_of_all μ fun _ => trivial).exists.choose⟩
  have hR : 0 ≤ o.R := (norm_nonneg _).trans (o.hb (.inl o.i) (Classical.arbitrary X))
  have bm (j) : BM (sensor (U := U) (R := o.R) j) := by
    refine ⟨(sensor_cont j).measurable,o.R,hR,fun y => ?_⟩
    simpa only [sensor,dist_zero_right] using Metric.mem_closedBall.mp (y j 1).property
  refine conditional_single A B extn bm ?_ hg P hP
  rw [o.graph.tensors o.s sensor sensor_cont]
  exact o.signal

end Failure
end Single
end Dynamics.JointRotation.Join
