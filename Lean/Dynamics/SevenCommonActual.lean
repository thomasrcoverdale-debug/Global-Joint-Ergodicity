import Dynamics.SevenCommonTransport
import Dynamics.SevenCommonEnumeration
import Dynamics.SevenTerm
import Dynamics.SevenPinActual

/-! # The transport certificate for an actual selected term

Use the fixed positive intersection attached to the term for every
slot. The marked label belongs to the retained tuple by construction. -/
open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join
open Plane.Shared Saturation Saturation.Inverse Saturation.Inverse.Ordered Ordered Ordered.Regression
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 2200
attribute [local instance high] Ordered.labelMeas Ordered.labelBorel Ordered.labelCompact Ordered.labelMetric
variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X}
  [IsProbabilityMeasure μ] {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ}
open Profiles
open scoped InnerProductSpace
open Diagonal Saturation.Inverse.Relative LocalChart
namespace Single.Failure
variable {moving : Set ι}
variable {o : Failure μ U ρ moving} [CompactSpace (Metric.closedBall (0:ℂ) o.R)]
  {A : Data μ U ρ (encode U o.hb) o.u o.s}
  {B : Obj A.layout}
open Axis
variable [Nonempty (B.val.base.L 0).X] [Nonempty (B.val.base.L 1).X]
  {d : (B.val.base.L 0).X → ℕ → Bool} {z : (B.val.base.L 1).X}

namespace Family.Term
variable {f : Family A B d z} (l : f.Term)

abbrev Groups := GroupField ((A.bottom B z).map d) (baseFibre A B z) (cells (B.val.base.L 0).μ d)
  f.L f.F f.H l.E l.mass

theorem groups (hd : FactorCode (B.val.base.L 0).μ (B.val.base.L 0).H d) :
    Nonempty l.Groups := by
  have md : Measurable d := hd.measurable.mono hd.le le_rfl
  haveI : IsProbabilityMeasure ((A.bottom B z).map d) := isProbabilityMeasure_map md.aemeasurable
  exact GroupField.exists_of_system l.mass f.fixed.local_system

variable {H Z : Type} [MetricSpace H] [Nonempty H] [AddCommGroup Z]
    [AddAction Z H] [IsIsometricVAdd Z H]

theorem actual (b : l.Groups) (p : Prepared A B d z)
    (name : (ℕ → Bool) → Option (Index o.s) → H)
    (T : o.s → ℤ → (ℕ → Bool) → (ℕ → Bool)) (shift : o.s → ℤ →+ Z)
    (pres : ∀ j n, MeasurePreserving (T j n) ((A.bottom B z).map d) ((A.bottom B z).map d))
    (travel : ∀ᵐ t ∂(A.bottom B z).map d, ∀ j n,
      GroupField.Travel (baseFibre A B z) (cells (B.val.base.L 0).μ d)
        f.L f.F f.H l.E l.mass name t (T j n t) (retainedShift A B j n) (shift j n))
    (indep : letI := f.ct
      letI : Nonempty o.s := ⟨⟨_,o.active⟩⟩
      Independent ((A.bottom B z).map d)
        (b.setting f.part name ⟨_,o.active⟩ T shift l.v l.incl)) :
    TransportAt A B d z l.a (fun j => f.sectionFn (l.v j)) := by
  letI := f.ct
  letI : Nonempty o.s := ⟨⟨_,o.active⟩⟩
  exact ⟨b.setting f.part name ⟨_,o.active⟩ T shift l.v l.incl,rfl,
    ⟨b.transport f.part name ⟨_,o.active⟩ T shift l.v l.incl f.fixed p.2.2.2
      (fun i => l.a i ∘ A.originalZero B) (retainedShift_zero A B) pres travel⟩,indep⟩

end Family.Term
end Single.Failure
end Dynamics.JointRotation.Join
