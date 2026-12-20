import Dynamics.SevenCommonActual
import Dynamics.SevenCommonPowers
import Dynamics.SevenRealized
import Dynamics.SevenOrbitTravel

/-! # From the counted-edge realization to actual transport -/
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

theorem realized (hd : FactorCode (B.val.base.L 0).μ (B.val.base.L 0).H d)
    (p : Prepared A B d z) (co : ∀ i j, Commute (U i) (U j))
    (P : group U →* Equiv.Perm (ℕ → Bool))
    (pres : ∀ g, MeasurePreserving ⇑(P g) ((A.bottom B z).map d) ((A.bottom B z).map d))
    (mot : ∀ᵐ t ∂(A.bottom B z).map d, ∀ g, Motion (baseFibre A B z)
      (cells (B.val.base.L 0).μ d) f.L f.F f.H t (P g t) (timeEquiv B 0 g))
    (real : letI : AddCommGroup (Additive (group U)) := Orbit.abelian co
      Realized ((A.bottom B z).map d) (baseFibre A B z) (cells (B.val.base.L 0).μ d)
        (joint B 0) (fun i => lower B i d) (globalKernel A B) f.L f.F f.H l.E
        (fun g : Additive (group U) => ⇑(P g.toMul)) (fun g => timeEquiv B 0 g.toMul)) :
    TransportAt A B d z l.a (fun j => f.sectionFn (l.v j)) := by
  have md : Measurable d := hd.measurable.mono hd.le le_rfl
  haveI : IsProbabilityMeasure ((A.bottom B z).map d) := isProbabilityMeasure_map md.aemeasurable
  letI := f.ct
  haveI : IsMarkovKernel (show Kernel (B.val.base.L 1).X (o.s → (B.val.base.L 0).X) from joint B 0) := joint_markov B 0
  letI : Nonempty o.s := ⟨⟨_,o.active⟩⟩
  letI : AddCommGroup (Additive (group U)) := Orbit.abelian co
  obtain ⟨b⟩ := l.groups hd
  obtain ⟨hp,hi,hc⟩ := Orbit.retained_laws P co pres o.input
  let T := Orbit.atTime P o.input
  have mp (j : o.s) (n : ℤ) : MeasurePreserving (T j n) ((A.bottom B z).map d)
      ((A.bottom B z).map d) := pres _
  cases real with
  | @mk H Z _ _ _ _ _ _ _ _ name hm shift act coord r s ne q mq hits =>
    let S (j : o.s) : ℤ →+ Z := shift.comp (Orbit.powers (U := U) o.input j)
    have travel : ∀ᵐ t ∂(A.bottom B z).map d, ∀ j n,
        GroupField.Travel (baseFibre A B z) (cells (B.val.base.L 0).μ d)
          f.L f.F f.H l.E l.mass name t (T j n t) (retainedShift A B j n) (S j n) := by
      filter_upwards [mot,act] with t ht he j n
      let g := Orbit.powers (U := U) o.input j n
      exact (ht g.toMul).travel (P := ⇑(P g.toMul)) (w := Function.uncurry name)
        l.mass (s := shift g) (fun m hm => he m hm g)
    exact l.actual b p name T S mp travel
      (b.independent f.part name f.fixed ⟨_,o.active⟩ T S l.v l.incl l.measurable hm
        (b.carries_travel mp travel) (Orbit.retained P o.input) hp hi hc coord r s ne q mq hits)

end Family.Term
end Single.Failure
end Dynamics.JointRotation.Join
