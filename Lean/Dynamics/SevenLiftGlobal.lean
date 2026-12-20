import Dynamics.SevenLift

/-! # Integrated global law and the same local list on a typical base fibre -/
open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join
open Plane.Shared Saturation Saturation.Inverse Saturation.Inverse.Ordered Ordered Ordered.Regression
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 2000
attribute [local instance high] Ordered.labelMeas Ordered.labelBorel Ordered.labelCompact Ordered.labelMetric
variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X}
  [IsProbabilityMeasure μ] {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ}
open Diagonal Saturation.Inverse.Relative
namespace Single.Failure
variable {moving : Set ι}
variable {o : Failure μ U ρ moving} [CompactSpace (Metric.closedBall (0:ℂ) o.R)]
  (A : Data μ U ρ (encode U o.hb) o.u o.s)
  (B : Obj A.layout)

open LocalChart Profiles

theorem global_mixture :
    ∀ᵐ z ∂(B.val.base.L 1).μ, baseFibre A B z =
      (condExpKernel (B.val.base.L 1).μ (B.val.label 1)).comap id (measurable_id'' (B.val.sub 1))
      ∘ₘ baseFibre A B z :=
  disintegrate_below (B.val.base.L 1).μ
    (B.property.restrictLabel (A.layout.last 0 A.ref)) (B.val.sub 1)

variable {u : (B.val.base.L 0).X → ℕ → Bool}

theorem global_side (hu : FactorCode (B.val.base.L 0).μ (B.val.base.L 0).H u) :
    ∀ᵐ z ∂(B.val.base.L 1).μ, ∀ᵐ w ∂baseFibre A B z, ∀ i : o.s,
      MeasurePreserving (Axis.lower B i u) (A.globalLaw B 1 w) ((A.bottom B z).map u) := by
  haveI : Nonempty (B.val.base.L 0).X :=
    ⟨(ae_of_all (B.val.base.L 0).μ fun _ => trivial).exists.choose⟩
  filter_upwards [base_bottom A B,ae_inside (Field.sub B.val (A.layout.earlier 0))
    (A.bottom_code B hu)] with z eq inside
  filter_upwards [eq,inside] with w e he
  rw [← e]
  exact he.2.2

variable [Nonempty (B.val.base.L 0).X] [Nonempty (B.val.base.L 1).X]
  {L : Index o.s → (B.val.base.L 0).X → ℂ}
  {F : Index o.s → Set (ℕ → Bool)}
  {E : Index o.s → Set (B.val.base.L 1).X}
  {W : o.s → Index o.s → Set (B.val.base.L 1).X}

theorem fixed_orth (hu : FactorCode (B.val.base.L 0).μ (B.val.base.L 0).H u)
    (lab : Axis.labels B u L F E W) :
    ∀ᵐ z ∂(B.val.base.L 1).μ, OrthList ((A.bottom B z).map u) (cells (B.val.base.L 0).μ u)
      F (withOne o.s L) := by
  have r := lab.1.ortho
  exact (transfer_bottom A B hu r.laws).mono fun _ h => ⟨r.bm,r.one,h⟩

end Single.Failure
end Dynamics.JointRotation.Join
