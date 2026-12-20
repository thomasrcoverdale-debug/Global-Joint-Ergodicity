import Dynamics.SixthLatticeNames

/-! # A single-law failure yields an actual projected return and marked square

There is no naming, centering, relative square, or extension hypothesis.
Only the one-layout graph tests are used. -/
open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Single
open Plane.Shared Saturation Saturation.Inverse Saturation.Inverse.Ordered Ordered Ordered.Regression
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 2200
set_option synthInstance.maxHeartbeats 180000
attribute [local instance high] Ordered.labelMeas Ordered.labelBorel Ordered.labelCompact Ordered.labelMetric

variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ}
    {moving : Set ι}

theorem direct_projected (hl : ∀ n, Law (ρ n)) (erg : ∀ i, Ergodic (U i) μ)
    (inv : ∀ i, Measurable ⇑(U i)⁻¹) (co : ∀ i j, Commute (U i) (U j))
    (hp : Pairs μ U ρ) (pure : Projected μ U ρ moving)
    {f : ι → X → ℂ} (hf : ∀ i, BM (f i)) (bad : ¬ Test μ U ρ f) :
    ∃ o : Failure μ U ρ moving,
      letI : CompactSpace (Metric.closedBall (0:ℂ) o.R) :=
        isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
      ∃ (A : Data μ U ρ (encode U o.hb) o.u o.s) (B : Obj A.layout)
        (_ : Nonempty (B.val.base.L 0).X) (d : (B.val.base.L 0).X → ℕ → Bool),
        A.ref = Sum.inl o.i ∧ A.chosen = o.i ∧ A.gen = modelTime U o.R o.i ∧
        Nonempty (Map A.raw B.val) ∧ Rich A.layout B ∧
        FactorCode (B.val.base.L 0).μ (B.val.base.L 0).H d ∧ Failure.SelectedReturn A B d := by
  obtain ⟨o⟩ := failure hl (fun i => Pres.of_ergodic (erg i) (inv i)) hp pure hf bad
  letI : CompactSpace (Metric.closedBall (0:ℂ) o.R) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  obtain ⟨A,_,ref,chosen,gen,_⟩ := o.saturated_rolls hl co
  obtain ⟨B,extn,sat,_⟩ := A.rich_saturation
  haveI : Nonempty (B.val.base.L 0).X :=
    ⟨(ae_of_all (B.val.base.L 0).μ fun _ => trivial).exists.choose⟩
  haveI : Nonempty (B.val.base.L 1).X :=
    ⟨(ae_of_all (B.val.base.L 1).μ fun _ => trivial).exists.choose⟩
  obtain ⟨d,r,hd,hr,hdx⟩ := Failure.exists_readable A B extn gen
  exact ⟨o,A,B,inferInstance,d,ref,chosen,gen,extn,sat,hd,
    Failure.projected_at_base A B extn gen erg inv pure hd hr hdx
      (Failure.rich_responses A B sat hd) (Failure.profiles A B sat hd)⟩

end Dynamics.JointRotation.Join.Single
