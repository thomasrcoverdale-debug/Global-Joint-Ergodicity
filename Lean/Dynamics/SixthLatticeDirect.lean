import Dynamics.SixthLatticeOriginal

/-! # Direct return on actual sampled layouts from failure of the one-copy graph test -/
open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Single
open Plane.Shared Saturation Saturation.Inverse Saturation.Inverse.Ordered Ordered Ordered.Regression
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1536
attribute [local instance high] Ordered.labelMeas Ordered.labelBorel Ordered.labelCompact Ordered.labelMetric

variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ}
    {moving : Set ι}

theorem direct (hl : ∀ n, Law (ρ n)) (hu : ∀ i, Pres μ (U i))
    (co : ∀ i j, Commute (U i) (U j))
    (hp : Pairs μ U ρ) (pure : Projected μ U ρ moving)
    {f : ι → X → ℂ} (hf : ∀ i, BM (f i)) (bad : ¬ Test μ U ρ f) :
    ∃ o : Failure μ U ρ moving,
      letI : CompactSpace (Metric.closedBall (0:ℂ) o.R) :=
        isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
      ∃ (A : Data μ U ρ (encode U o.hb) o.u o.s) (B : Obj A.layout),
        A.ref = Sum.inl o.i ∧ A.chosen = o.i ∧ Nonempty (Map A.raw B.val) ∧
        Saturated A.layout B ∧
        (∀ R c, Axis.Legal A.layout R c → Admissible A.layout (A.axis.rolled B R c)) ∧
        ∃ w, Failure.GoodGlobal A B w ∧
          tensorValue (fun j : o.s => sensor j.val) (keep o.s (Failure.globalPoint A B w)) ≠ 0 ∧
          Joint.Strip.Positive (fun n => Joint.Strip.mean (ρ n)
            (fun p => ‖∫ y, ∏ i : o.s, sensor i.val
              (A.originalZero B (A.translateZero B (p,p) i y)) ∂A.bottom B w‖)) := by
  obtain ⟨o⟩ := failure hl hu hp pure hf bad
  letI : CompactSpace (Metric.closedBall (0:ℂ) o.R) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  obtain ⟨A,B,ref,chosen,_,extn,sat,roll⟩ := o.saturated_rolls hl co
  obtain ⟨w,_,good,ne,_,pos⟩ := Failure.original_single A B extn
    (ae_of_all _ fun _ => trivial) (fun _ : Unit => Set.univ) (fun _ => MeasurableSet.univ)
  exact ⟨o,A,B,ref,chosen,extn,sat,roll,w,good,ne,pos⟩

end Dynamics.JointRotation.Join.Single
