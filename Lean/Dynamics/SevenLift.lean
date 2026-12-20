import Dynamics.SixthLatticeNames
import Dynamics.SevenLiftPartner

/-! # Conditional draws of one level-one row over the earlier label

The label at the earlier level is a factor of the chosen slot parameter.
Disintegrating one more time over that parameter gives the existing cells
kernel mixed against the bottom code, independently of the selected slot. -/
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

theorem base_slot :
    ∀ᵐ z ∂(B.val.base.L 1).μ, ∀ i : o.s,
      MeasurePreserving (fun w => slots B 0 w i) (baseFibre A B z) (A.bottom B z) := by
  apply ae_all_iff.mpr
  intro i
  let f := A.layout.last 0 i.val
  have hp := B.val.base.preserve f
  have sub := (MeasurableSpace.comap_mono (B.val.sub 0)).trans hp.measurable.comap_le
  have h : ∀ᵐ z ∂(B.val.base.L 1).μ,
      MeasurePreserving (B.val.base.face f)
        (condExpKernel (B.val.base.L 1).μ ((B.val.label 0).comap (B.val.base.face f)) z)
        (condExpKernel (B.val.base.L 0).μ (B.val.label 0) (B.val.base.face f z)) := by
    apply kernel_of_regression sub (B.val.sub _) hp
    rintro g hg ⟨b,hb⟩
    exact transfer_ce (B := B.val.base.L 0) hp (B.val.sub _)
      ((integrable_const b).mono' hg.aestronglyMeasurable (ae_of_all _ hb))
  have he : (B.val.label 0).comap (B.val.base.face f) = (A.layout.earlier 0).read B.val :=
    B.property.common 0 i.val
  rw [he] at h
  filter_upwards [h] with z hz
  exact ⟨hp.measurable,hz.map_eq.trans
    (level_agrees B f (A.layout.last 0 A.ref) rfl z)⟩

theorem slot_mixture [Nonempty (B.val.base.L 1).X] {u : (B.val.base.L 0).X → ℕ → Bool}
    (hu : FactorCode (B.val.base.L 0).μ (B.val.base.L 0).H u) :
    ∀ᵐ z ∂(B.val.base.L 1).μ, ∀ i : o.s,
      baseFibre A B z = cells (B.val.base.L 1).μ (Axis.lower B i u) ∘ₘ ((A.bottom B z).map u) := by
  apply ae_all_iff.mpr
  intro i
  let f := A.layout.last 0 i.val
  have hp := B.val.base.preserve f
  have hc := hu.pull_code hp
  have sub : (A.layout.earlier 0).read B.val ≤
      (B.val.base.L 0).H.comap (B.val.base.face f) :=
    (B.property.common 0 i.val).symm.le.trans (MeasurableSpace.comap_mono (B.property.included 0))
  have hm := hu.measurable.mono hu.le le_rfl
  filter_upwards [disintegrate_below (B.val.base.L 1).μ sub hc.le,
    ae_inside (sub.trans hc.le) hc.cells_eq,base_slot A B] with z hz he hs
  have h := mixture_code (hm.comp hp.measurable) hz he
  rw [← (hs i).map_eq,Measure.map_map hm (hs i).measurable]
  exact h
end Single.Failure
end Dynamics.JointRotation.Join
