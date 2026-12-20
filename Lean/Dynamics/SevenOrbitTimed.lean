import Dynamics.SevenOrbitActual

/-! # Simultaneous shared-global and tuple laws at the chosen base -/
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
  (A : Data μ U ρ (encode U o.hb) o.u o.s)
  (B : Obj A.layout)
open Axis
variable [Nonempty (B.val.base.L 0).X]
  {d : (B.val.base.L 0).X → ℕ → Bool}
  {P : group U →* Equiv.Perm (ℕ → Bool)}

theorem orbit_timed (hd : FactorCode (B.val.base.L 0).μ (B.val.base.L 0).H d)
    (link : ∀ᵐ y ∂(B.val.base.L 0).μ, ∀ g, d (timeArrow B 0 g y) = P g (d y)) :
    ∀ᵐ z ∂(B.val.base.L 1).μ, ∀ g, ∀ᵐ q ∂baseFibre A B z,
      (∀ i : o.s, lower B i d (timeArrow B 1 g q) = P g (lower B i d q)) ∧
      MeasurePreserving (fun y i => timeEquiv B 0 g (y i))
        (joint B 0 q) (joint B 0 (timeArrow B 1 g q)) := by
  filter_upwards [ae_inside (Field.sub B.val (A.layout.earlier 0))
    ((orbit_change A B hd link).and (timeArrow_joint B))] with z hz g
  exact hz.mono fun _ h => ⟨fun i => (h.1 g i).1,h.2 g⟩

omit [Nonempty (B.val.base.L 0).X] in
theorem orbit_keep :
    ∀ᵐ z ∂(B.val.base.L 1).μ, ∀ g, ∀ᵐ b ∂baseFibre A B z,
      MeasurePreserving (timeArrow B 1 g) (globalKernel A B b) (globalKernel A B b) := by
  exact ae_all_iff.mpr fun g =>
    ae_inside (Field.sub B.val (A.layout.earlier 0)) (timeArrow_global B 1 g)

end Single.Failure
end Dynamics.JointRotation.Join
