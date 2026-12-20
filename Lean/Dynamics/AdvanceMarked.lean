import Dynamics.AdvanceMarkedGraph
import Dynamics.JoinMarked

/-!
A strengthening of the marked joining used in the proof of Theorem D.
The marked slot, the averaged law, the distribution of the individual
laws and their returns to actual layouts use one common ultrafilter.
-/

open Filter MeasureTheory Topology
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join
set_option synthInstance.maxSize 512

variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ}

/-- In addition to the original inputs to the inverse problem, keep an
individual graph law in support on which the marked tensor is nonzero.
The barycenter has independent proper marginals. Individual laws need not. -/
def MarkedLaw (μ : Measure X) [IsProbabilityMeasure μ] (U : ι → Equiv.Perm X)
    (ρ : ℕ → Times ι → ℝ) : Prop :=
  Initial μ U ρ ∧
  ∃ (u : Ultrafilter ℕ) (s : Finset (Slots ι)) (v : Tests ι X) (i : Slots ι)
    (R : ℝ) (hb : ∀ j x, ‖v j x‖ ≤ R)
    (hu : ∀ j, Pres μ (U j)) (hc : Measurable (encode U hb))
    (ν : Measure (Slots ι → Model U R)) (θ : ProbabilityMeasure (Slots ι → Model U R)),
    Minimal μ U ρ u s ∧ i ∈ s ∧ (∀ j, BM (v j)) ∧
    (∀ j ∈ s, (∫ x, v j x ∂μ) = 0) ∧ ¬ Approx μ (useMap U i) (v i) ∧
    moment μ U ρ u s v ≠ 0 ∧ IsProbabilityMeasure ν ∧
    GraphLimit μ U ρ u (encode U hb) ν ∧
    (∀ t, t ⊂ s → ν.map (fun y (j : t) => y j.val) = Measure.pi (fun _ : t => μ.map (encode U hb))) ∧
    NestedLimit (fun n => twice (ρ n)) u (pointLaw hu hc) ν ∧
    Occurs (fun n => twice (ρ n)) u (pointLaw hu hc) θ ∧
    (∫ y, ∏ j ∈ s, sensor j (y j) ∂(θ : Measure (Slots ι → Model U R))) ≠ 0 ∧
    (∀ j, (θ : Measure (Slots ι → Model U R)).map (fun y => y j) = μ.map (encode U hb)) ∧
    ((∀ j k, Commute (U j) (U k)) →
      ∀ j m, MeasurePreserving (fun y : Slots ι → Model U R =>
        fun k => shift (generator U j ^ (m : ℤ)) (y k))
        (θ : Measure (Slots ι → Model U R)) (θ : Measure (Slots ι → Model U R)))

theorem Initial.marked_law (h : Initial μ U ρ) (hl : ∀ n, Law (ρ n))
    (hu : ∀ i, Pres μ (U i)) : MarkedLaw μ U ρ := by
  obtain ⟨u,s,v,i,hs,hi,hv,hz,ha,hn,_⟩ := h.marked hl
  obtain ⟨R,hb⟩ := uniform_bound hv
  letI : CompactSpace (Metric.closedBall (0:ℂ) R) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hc := enc_meas hu hv hb
  obtain ⟨ν,hν,hg⟩ := graph_limit hl hu hc u
  have hd := hg.distribution hl hu hc
  let F (y : Slots ι → Model U R) := ∏ j ∈ s, sensor j (y j)
  have hF : Continuous F :=
    continuous_finset_prod _ fun j _ => (sensor_cont j).comp (continuous_apply j)
  have hne : (∫ y, F y ∂ν) ≠ 0 := by
    unfold F
    rw [hg.tensors s sensor sensor_cont]
    exact hn
  obtain ⟨θ,ht,hθ⟩ := hd.select hF hne
  refine ⟨h,u,s,v,i,R,hb,hu,hc,ν,θ,hs,hi,hv,hz,ha,hn,hν,hg,
    fun t h' => hg.proper_law hc hs.1 (hs.2.2.1 t h'),hd,ht,hθ,ht.marginal,?_⟩
  intro co j m
  apply ht.invariant co j m _ (shift_cont _)
  intro x
  rw [← enc_shift,Subgroup.coe_zpow]
  rfl

end Dynamics.JointRotation.Join
