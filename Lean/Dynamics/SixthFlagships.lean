import Dynamics.SixthProjected
import Dynamics.SixthDiagonalCriterion

/-! # Failure of A or B forces detection and positive projected return
The same extension, marked generator and action are used throughout. -/
open MeasureTheory ProbabilityTheory Filter Finset Topology
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation
open Diagonal Join Offset Convergence
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 2000000
variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X}
  [IsProbabilityMeasure μ] {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ}

namespace Join.Obstruction
open Ordered Saturation.Inverse.Ordered
attribute [local instance high] Ordered.labelMeas Ordered.labelBorel Ordered.labelCompact Ordered.labelMetric


def ProjectedStage (o : Obstruction μ U ρ) : Prop :=
  letI : CompactSpace (Metric.closedBall (0:ℂ) o.R) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  ∃ (A : Data μ U ρ (encode U o.hb) o.u o.s) (B : Obj A.layout)
      (_ : Nonempty (B.val.base.L 0).X) (_ : Nonempty (B.val.base.L 1).X) (f : Slots ι → Model U o.R → ℂ),
    A.ref = o.i ∧ A.chosen = o.index ∧ A.gen = modelTime U o.R o.index ∧
    Nonempty (Map A.raw B.val) ∧ Rich A.layout B ∧ o.Marked o.index f ∧
    DetectedFamily A B f ∧ (∀ i j : o.s, ∀ᵐ x ∂(B.val.base.L 2).μ, A.axis.FullCommon B i j x) ∧
    ProjectedReturn A B

theorem DetectedStage.projected_stage {o : Obstruction μ U ρ} (h : o.DetectedStage) :
    o.ProjectedStage := by
  letI : CompactSpace (Metric.closedBall (0:ℂ) o.R) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  obtain ⟨A,B,f,ref,chosen,gen,extn,sat,_,_,mark,_,det,sq,_⟩ := h
  haveI : Nonempty (B.val.base.L 0).X :=
    ⟨(ae_of_all (B.val.base.L 0).μ fun _ => trivial).exists.choose⟩
  haveI : Nonempty (B.val.base.L 1).X :=
    ⟨(ae_of_all (B.val.base.L 1).μ fun _ => trivial).exists.choose⟩
  exact ⟨A,B,inferInstance,inferInstance,f,ref,chosen,gen,extn,sat,mark,det,sq,
    mark.projected A B extn sat gen⟩
end Join.Obstruction

theorem projected_failure_A (hl : ∀ n, Law (ρ n)) (hc : Cancels ρ) (bad : ¬ Global ρ) :
    ∃ (Y : Type) (_ : MeasurableSpace Y) (ν : Measure Y) (_ : IsProbabilityMeasure ν)
        (V : ι → Equiv.Perm Y) (o : Obstruction ν V ρ),
      (∀ i, Ergodic (V i) ν) ∧ (∀ i, Measurable ⇑(V i)⁻¹) ∧
      (∀ i j, Commute (V i) (V j)) ∧ o.Reduced ∧ o.Remaining ∧ o.DetectedStage ∧ o.ProjectedStage := by
  obtain ⟨Y,mY,ν,hν,V,o,he,hi,co,h,r,d⟩ := detected_failure_A hl hc bad
  exact ⟨Y,mY,ν,hν,V,o,he,hi,co,h,r,d,d.projected_stage⟩

theorem projected_failure_B (hl : ∀ n, Law (ρ n)) (ac : CountableAC ρ)
    (he : ∀ j, Ergodic (U j) μ) (hi : ∀ j, Measurable ⇑(U j)⁻¹)
    (co : ∀ i j, Commute (U i) (U j)) (bad : ¬ UniformReduction μ U ρ) :
    ∃ (Y : Type) (V : ι → Equiv.Perm Y) (ν : Measure (Model V 1)) (_ : IsProbabilityMeasure ν)
        (r : ℕ → Times ι → ℝ) (o : Obstruction ν (coded V) r),
      (∀ i j, Commute (V i) (V j)) ∧ (∀ j, Ergodic (coded V j) ν) ∧
      (∀ n, Law (r n)) ∧ CountableAC r ∧ PairTests ν (coded V) r ∧ PureTests ν (coded V) r ∧
      o.Reduced ∧ o.Remaining ∧ o.DetectedStage ∧ o.ProjectedStage := by
  obtain ⟨Y,V,ν,hν,r,o,cv,ev,hr,ar,pair,pure,h,rem,d⟩ := detected_failure_B hl ac he hi co bad
  exact ⟨Y,V,ν,hν,r,o,cv,ev,hr,ar,pair,pure,h,rem,d,d.projected_stage⟩

end Dynamics.JointRotation


