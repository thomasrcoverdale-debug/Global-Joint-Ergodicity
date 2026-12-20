import Dynamics.SevenCommonDone
import Dynamics.SevenEndpoint
import Dynamics.SevenOrbitTimed

/-! # Applying the realization on the actual laws

Choose one action on the original factor code.  All the laws needed to
transport a term then hold on a common set of earlier bases.  They are
independent of the later choice of dictionary and positive term. -/
open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Single
open Plane.Shared Saturation Saturation.Inverse Saturation.Inverse.Ordered Ordered Ordered.Regression
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 2200
attribute [local instance high] Ordered.labelMeas Ordered.labelBorel Ordered.labelCompact Ordered.labelMetric
open Profiles Diagonal Saturation.Inverse.Relative LocalChart Failure Axis

def LawsRealized (ι : Type) [Fintype ι] : Prop :=
  ∀ {Y : Type} [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
    (V : ι → Equiv.Perm Y) (r : ℕ → Times ι → ℝ) (M : Set ι) (o : Failure ν V r M),
    letI : CompactSpace (Metric.closedBall (0:ℂ) o.R) :=
      isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    ∀ (A : Data ν V r (encode V o.hb) o.u o.s) (B : Obj A.layout)
      [Nonempty (B.val.base.L 0).X] [Nonempty (B.val.base.L 1).X]
      (co : ∀ i j, Commute (V i) (V j)), Rich A.layout B →
      ∀ d, FactorCode (B.val.base.L 0).μ (B.val.base.L 0).H d →
      ∀ P : group V →* Equiv.Perm (ℕ → Bool), (∀ g, Measurable ⇑(P g)) →
      (∀ᵐ y ∂(B.val.base.L 0).μ, ∀ g, d (timeArrow B 0 g y) = P g (d y)) →
      ∀ᵐ z ∂(B.val.base.L 1).μ, ∀ f : Family A B d z, ∀ l : f.Term,
      (∀ g, MeasurePreserving ⇑(P g) ((A.bottom B z).map d) ((A.bottom B z).map d)) →
      (∀ᵐ t ∂(A.bottom B z).map d, ∀ g, Motion (baseFibre A B z)
        (cells (B.val.base.L 0).μ d) f.L f.F f.H t (P g t) (timeEquiv B 0 g)) →
      (∀ g, ∀ᵐ b ∂baseFibre A B z,
        MeasurePreserving (timeArrow B 1 g) (globalKernel A B b) (globalKernel A B b)) →
      (∀ g, ∀ᵐ q ∂baseFibre A B z,
        (∀ i : o.s, lower B i d (timeArrow B 1 g q) = P g (lower B i d q)) ∧
        MeasurePreserving (fun y i => timeEquiv B 0 g (y i))
          (joint B 0 q) (joint B 0 (timeArrow B 1 g q))) →
      letI : AddCommGroup (Additive (group V)) := Orbit.abelian co
      Realized ((A.bottom B z).map d) (baseFibre A B z) (cells (B.val.base.L 0).μ d)
        (joint B 0) (fun i => lower B i d) (globalKernel A B) f.L f.F f.H l.E
        (fun g : Additive (group V) => ⇑(P g.toMul)) (fun g => timeEquiv B 0 g.toMul)

theorem common_of_laws {ι : Type} [Fintype ι] (laws : LawsRealized ι) : CommonTransport ι := by
  intro Y _ ν _ V r M _ _ _ _ co _ _ o
  letI : CompactSpace (Metric.closedBall (0:ℂ) o.R) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  intro A B _ _ _ _ _ _ sat d hd
  obtain ⟨P,mp,link,pres⟩ := coded_orbit A B hd
  filter_upwards [pres,orbit_rows A B hd mp link,orbit_keep A B,orbit_timed A B hd link,
    laws ν V r M o A B co sat d hd P mp link] with z hz rows keep timed real p f
  filter_upwards with _ l _
  have mot := rows f.L f.F f.W f.H f.fixed
  exact l.realized hd p co P hz.2.1 mot (real f l hz.2.1 mot keep timed)

end Dynamics.JointRotation.Join.Single
