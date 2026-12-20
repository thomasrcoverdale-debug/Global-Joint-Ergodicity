import Dynamics.SixthLatticeMinimal
import Dynamics.FifthSaturationSignal

/-! # A marked compact model for the original single-layout test -/
open MeasureTheory Filter Topology Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Single
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 1024

variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ}
    {moving : Set ι}

structure Failure (μ : Measure X) [IsProbabilityMeasure μ] (U : ι → Equiv.Perm X)
    (ρ : ℕ → Times ι → ℝ) (moving : Set ι) where
  u : Ultrafilter ℕ
  s : Finset (Slots ι)
  v : Tests ι X
  i : ι
  R : ℝ
  hb : ∀ j x, ‖v j x‖ ≤ R
  hu : ∀ j, Pres μ (U j)
  hc : Measurable (encode U hb)
  ν : Measure (Slots ι → Model U R)
  minimal : Minimal μ U ρ u s
  sub : s ⊆ first ι
  active : Sum.inl i ∈ s
  moves : i ∈ moving
  bounded : ∀ j, BM (v j)
  centered : ∀ j ∈ s, (∫ x, v j x ∂μ) = 0
  marked : ¬ Approx μ (U i) (v (.inl i))
  signal : moment μ U ρ u s v ≠ 0
  probability : IsProbabilityMeasure ν
  graph : GraphLimit μ U ρ u (encode U hb) ν
  proper : ∀ t, t ⊂ s → ν.map (fun y (j : t) => y j.val) = Measure.pi (fun _ : t => μ.map (encode U hb))
  nested : NestedLimit (fun n => twice (ρ n)) u (pointLaw hu hc) ν

theorem failure (hl : ∀ n, Law (ρ n)) (hu : ∀ i, Pres μ (U i))
    (hp : Pairs μ U ρ) (pure : Projected μ U ρ moving)
    {f : ι → X → ℂ} (hf : ∀ i, BM (f i)) (bad : ¬ Test μ U ρ f) :
    Nonempty (Failure μ U ρ moving) := by
  obtain ⟨u,s,v,i,sub,hs,hi,hm,hv,hz,ha,hn⟩ := marked hl hu hp pure hf bad
  obtain ⟨R,hb⟩ := uniform_bound hv
  letI : CompactSpace (Metric.closedBall (0:ℂ) R) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hc := enc_meas hu hv hb
  obtain ⟨ν,hν,hg⟩ := graph_limit hl hu hc u
  exact ⟨⟨u,s,v,i,R,hb,hu,hc,ν,hs,sub,hi,hm,hv,hz,ha,hn,hν,hg,
    fun t h => hg.proper_law hc hs.1 (hs.2.2.1 t h),hg.distribution hl hu hc⟩⟩

namespace Failure
open Ordered Saturation.Inverse.Ordered
attribute [local instance high] labelMeas labelBorel labelCompact labelMetric

/-- The generator used for the canonical maximal distal parameter at
every level is the generator of the marked slot. -/
theorem saturated_rolls (o : Failure μ U ρ moving) (hl : ∀ k, Law (ρ k))
    (co : ∀ i j, Commute (U i) (U j)) :
    letI : CompactSpace (Metric.closedBall (0:ℂ) o.R) :=
      isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    ∃ (A : Data μ U ρ (encode U o.hb) o.u o.s) (B : Obj A.layout),
      A.ref = Sum.inl o.i ∧ A.chosen = o.i ∧ A.gen = modelTime U o.R o.i ∧
      Nonempty (Map A.raw B.val) ∧ Saturated A.layout B ∧
      ∀ R c, Axis.Legal A.layout R c → Admissible A.layout (A.axis.rolled B R c) := by
  letI : CompactSpace (Metric.closedBall (0:ℂ) o.R) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  obtain ⟨σ,hσ⟩ := distributions o.hu o.hc hl o.u
  let A : Data μ U ρ (encode U o.hb) o.u o.s :=
    { hu := o.hu, hc := o.hc, hl := hl, co := co, bad := o.minimal,
      σ := σ, dist := hσ, action := observationAction U o.R,
      cont := fun g => shift_cont g, equiv := fun g x => enc_shift o.hb g x,
      chosen := o.i, ref := Sum.inl o.i }
  obtain ⟨B,e,sat,roll⟩ := A.saturation
  exact ⟨A,B,rfl,rfl,rfl,e,sat,roll⟩

variable (o : Failure μ U ρ moving) [CompactSpace (Metric.closedBall (0:ℂ) o.R)]
    (A : Data μ U ρ (encode U o.hb) o.u o.s) (B : Obj A.layout)

/-- The saturated extension retains the original graph law. -/
theorem retained :
    MeasurePreserving (fun x => tuple (B.val.base.observe 1 x)) (B.val.base.L 1).μ o.ν := by
  haveI := o.probability
  exact ((A.dist 1).tuple_law o.nested).comp (B.val.base.original 1)

theorem signal_at_level :
    (∫ x, ∏ j ∈ o.s, sensor j (tuple (B.val.base.observe 1 x) j) ∂(B.val.base.L 1).μ) ≠ 0 := by
  let F (y : Slots ι → Model U o.R) := ∏ j ∈ o.s, sensor j (y j)
  have hF : Continuous F :=
    continuous_finset_prod _ fun j _ => (sensor_cont j).comp (continuous_apply j)
  have h := o.retained A B
  have e : (∫ y, F y ∂o.ν) ≠ 0 := by
    unfold F
    rw [o.graph.tensors o.s sensor sensor_cont]
    exact o.signal
  rw [← h.map_eq,integral_map h.measurable.aemeasurable hF.aestronglyMeasurable] at e
  exact e

end Failure
end Dynamics.JointRotation.Join.Single
