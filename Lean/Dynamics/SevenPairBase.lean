import Dynamics.SevenPair
import Dynamics.SixthLatticeNames

/-! # Integrated proper pair law on a typical earlier base
The second parameter given the first is independent of that first
parameter, with the appropriate shared earlier base held fixed. -/
open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join
open Plane.Shared Saturation Saturation.Inverse Saturation.Inverse.Ordered Ordered Ordered.Regression
set_option maxHeartbeats 2400000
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

theorem earlier_slot (i : o.s) :
    ∀ᵐ z ∂(B.val.base.L 1).μ, MeasurePreserving (fun p => slots B 0 p i)
      (baseFibre A B z) (A.bottom B z) := by
  let f := A.layout.last 0 i
  let r := A.layout.last 0 A.ref
  have mp := B.val.base.preserve f
  have sub := Field.sub B.val (A.layout.earlier 0)
  have h : ∀ᵐ z ∂(B.val.base.L 1).μ, MeasurePreserving (B.val.base.face f)
      (baseFibre A B z) (condExpKernel (B.val.base.L 0).μ (B.val.label 0) (B.val.base.face f z)) := by
    apply kernel_of_regression sub (B.val.sub _) mp
    intro g mg bg
    rw [← B.property.common 0 i]
    obtain ⟨b,hb⟩ := bg
    exact transfer_ce (B := B.val.base.L 0) mp (B.val.sub _)
      ((integrable_const b).mono' mg.aestronglyMeasurable (ae_of_all _ hb))
  filter_upwards [h] with z hz
  exact ⟨mp.measurable,hz.map_eq.trans (level_agrees B f r rfl z)⟩

variable [Nonempty (B.val.base.L 1).X] {u : (B.val.base.L 0).X → ℕ → Bool}

theorem pair_integrated (hu : FactorCode (B.val.base.L 0).μ (B.val.base.L 0).H u)
    (i j : o.s) (ne : i ≠ j) :
    ∀ᵐ p ∂(B.val.base.L 1).μ,
      (cells (B.val.base.L 1).μ (Axis.lower B i u) (Axis.lower B i u p)).map
        (Axis.lower B j u) = (A.bottom B p).map u := by
  have card : 3 ≤ Fintype.card o.s := by simpa using o.minimal.2.1
  let f := A.layout.last 0 j
  let r := A.layout.last 0 A.ref
  have mu := hu.measurable.mono hu.le le_rfl
  have eq := (hu.pull_code (B.val.base.preserve (A.layout.last 0 i))).cells_eq
  filter_upwards [eq,Axis.pair_kernel B card i j ne] with p ep hp
  refine Eq.trans ?_ (congrArg (Measure.map u) (level_agrees B f r rfl p))
  refine Eq.trans ?_ (congrArg (Measure.map u) hp.map_eq)
  rw [Measure.map_map mu hp.measurable]
  exact congrArg (Measure.map (Axis.lower B j u)) ep

theorem pair_marginal (hu : FactorCode (B.val.base.L 0).μ (B.val.base.L 0).H u) :
    ∀ᵐ z ∂(B.val.base.L 1).μ, ∀ i j : o.s, i ≠ j →
      ∀ᵐ t ∂(A.bottom B z).map u, (cells (B.val.base.L 1).μ (Axis.lower B i u) t).map
        (Axis.lower B j u) = (A.bottom B z).map u := by
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
  by_cases ne : i ≠ j
  · have h := ae_inside (Field.sub B.val (A.layout.earlier 0)) (pair_integrated A B hu i j ne)
    filter_upwards [h,base_bottom A B,earlier_slot A B i] with z hz eq mp _
    have mu := hu.measurable.mono hu.le le_rfl
    have hp : MeasurePreserving (Axis.lower B i u) (baseFibre A B z) ((A.bottom B z).map u) :=
      (show MeasurePreserving u (A.bottom B z) ((A.bottom B z).map u) from ⟨mu,rfl⟩).comp mp
    rw [← hp.map_eq]
    apply lift_ae_on_code hp.measurable
    filter_upwards [hz,eq] with w hw ew
    exact hw.trans ((congrArg (Measure.map u) ew).trans hp.map_eq.symm)
  · exact ae_of_all _ fun _ hj => (ne hj).elim

end Single.Failure
end Dynamics.JointRotation.Join
