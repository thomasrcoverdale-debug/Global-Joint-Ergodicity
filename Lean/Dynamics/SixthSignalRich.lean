import Dynamics.SixthSignalEnd
import Dynamics.SixthUngroupDetect

/-! # The response holds before any choice of profile or local line -/
open MeasureTheory ProbabilityTheory Filter
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join
open Plane.Shared Saturation Saturation.Inverse Saturation.Inverse.Ordered Ordered
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1536
variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X}
  [IsProbabilityMeasure μ] {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ}
namespace Obstruction
variable {o : Obstruction μ U ρ} [CompactSpace (Metric.closedBall (0:ℂ) o.R)]
  (A : Data μ U ρ (encode U o.hb) o.u o.s)
  (B : Obj A.layout)
  [Nonempty (B.val.base.L 0).X]
  {u : (B.val.base.L 0).X → ℕ → Bool}

/-- Any system of profiles naming the exact vectors on a typical global
has the needed response. The family can depend on that global. -/
theorem rich_responses (sat : Rich A.layout B)
    (hu : FactorCode (B.val.base.L 0).μ (B.val.base.L 0).H u)
    :
    ∀ᵐ w ∂(B.val.base.L 1).μ, ∀ {J : Type} (P : J → Set (B.val.base.L 1).X)
      (χ : o.s → J → (B.val.base.L 0).X → ℂ),
      Profiles.NamedAt (cells (B.val.base.L 0).μ u) (joint B 0)
        (fun i => u ∘ (fun z => slots B 0 z i)) (A.globalLaw B 1) P χ w →
      FibreResponse (A.globalLaw B 1 w) (joint B 0)
        (fun i => u ∘ (fun z => slots B 0 z i)) (cells (B.val.base.L 0).μ u)
        (A.originalZero B) χ P w := by
  have card : 3 ≤ Fintype.card o.s := by simpa using o.minimal.2.1
  apply fibre_responses A B sat hu
  intro i
  have ok := A.legal_empty i.property
  exact ae_all_iff.mpr fun l => ae_all_iff.mpr fun t =>
    A.axis.block_pair B i i t l sat.sat A.closed ok ok card

end Obstruction
end Dynamics.JointRotation.Join
