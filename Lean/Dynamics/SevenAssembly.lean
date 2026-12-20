import Dynamics.SevenFromGrid
import Dynamics.SevenSyncCode
import Dynamics.SevenSwap
import Dynamics.SevenOrbitFinish
import Dynamics.SevenCommonApply

/-! # Concrete conditional square gives transport on the saturated system

Choose the row code and obtain the square before any choice of profile.
Its two global laws can then be restricted to the selected positive event. -/
open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Single
open Plane.Shared Saturation Saturation.Inverse Saturation.Inverse.Ordered Ordered Ordered.Regression
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2800
attribute [local instance high] Ordered.labelMeas Ordered.labelBorel Ordered.labelCompact Ordered.labelMetric
open Profiles Diagonal Saturation.Inverse.Relative LocalChart Failure Axis

def SquareInput (ι : Type) [Fintype ι] : Prop :=
  ∀ {Y : Type} [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
    (V : ι → Equiv.Perm Y) (r : ℕ → Times ι → ℝ) (M : Set ι) (o : Failure ν V r M),
    letI : CompactSpace (Metric.closedBall (0:ℂ) o.R) :=
      isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    ∀ (A : Data ν V r (encode V o.hb) o.u o.s) (B : Obj A.layout)
      [Nonempty (B.val.base.L 0).X] [Nonempty (B.val.base.L 1).X],
      Rich A.layout B →
      ∀ d, FactorCode (B.val.base.L 0).μ (B.val.base.L 0).H d →
      ∀ (C : (B.val.base.L 1).X → ℕ → Bool) (mC : Measurable[(B.val.base.L 1).H] C)
        (me : ∀ i : o.s, Measurable (lower B i d)) (i : o.s),
      ∀ᵐ w ∂(B.val.base.L 2).μ,
        GridLaw (joint B 0) me (mC.mono (B.val.base.L 1).sub le_rfl)
          (fun j => A.axis.row B 1 j) (fun j => diagColumn B j)
          (A.globalLaw B 1 (A.axis.row B 1 i w)) (A.globalLaw B 1 (diagColumn B i w))

theorem laws_of_square {ι : Type} [Fintype ι] (square : SquareInput ι) :
    LawsRealized ι := by
  intro Y _ ν _ V r M o
  letI : CompactSpace (Metric.closedBall (0:ℂ) o.R) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  intro A B _ _ co sat d hd P _ _
  obtain ⟨C,mC,me,mx⟩ := row_code B hd
  have mc := mC.mono (B.val.base.L 1).sub le_rfl
  have md : Measurable d := hd.measurable.mono hd.le le_rfl
  have ml (j : o.s) : Measurable (lower B j d) :=
    md.comp (B.val.base.preserve (A.layout.last 0 j)).measurable
  let i : o.s := ⟨_,o.active⟩
  have pair := global_pair A B i sat
    (P := GridLaw (joint B 0) ml mc (fun j => A.axis.row B 1 j) (fun j => diagColumn B j))
    (square ν V r M o A B sat d hd C mC ml i)
  filter_upwards [pair] with z hz f l pres mot keep timed
  letI : MeasurableSpace (Option (Index o.s)) := ⊤
  letI : MeasurableSingletonClass (Option (Index o.s)) := ⟨fun _ => trivial⟩
  letI : AddCommGroup (Additive (group V)) := Orbit.abelian co
  letI : Countable (Additive (group V)) := inferInstanceAs (Countable (group V))
  letI := f.ct
  haveI : IsMarkovKernel (show Kernel (B.val.base.L 1).X (o.s → (B.val.base.L 0).X) from joint B 0) :=
    joint_markov B 0
  haveI : IsProbabilityMeasure ((A.bottom B z).map d) := isProbabilityMeasure_map md.aemeasurable
  exact f.fixed.from_grid l.measurable f.part l.mass mc me mx
    (p := fun j => A.axis.row B 1 j) (q := fun j => diagColumn B j) hz
    (l.time_laws hd co P pres mot keep timed)

theorem SquareInput.profile {ι : Type} [Fintype ι] (square : SquareInput ι) :
    ProfileTransport ι := CommonTransport.profile (common_of_laws (laws_of_square square))

end Dynamics.JointRotation.Join.Single
