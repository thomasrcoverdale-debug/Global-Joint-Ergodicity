import Dynamics.AdvanceMarked
import Dynamics.AdvanceMarkedTensor

/-!
Apply the weak-topology and tensor arguments directly to graphs in
the original doubled laws. This is the open-neighborhood passage in
§6. Neither the test nor the perturbation needs to be continuous.
-/

open Filter MeasureTheory Topology Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join

variable {ι X K : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ} {u : Ultrafilter ℕ}
  [MeasurableSpace K] {code : X → K}
  {hu : ∀ i, Pres μ (U i)} {hc : Measurable code}

omit [Fintype ι] in
theorem pointLaw.sides (p : PairTimes ι) :
    Sides (μ.map code) (pointLaw hu hc p) := by
  intro j
  change (μ.map (observed U code p)).map (fun y => y j) = μ.map code
  rw [Measure.map_map (measurable_pi_apply j) (observed_meas hu hc p)]
  have hp := preserve hu j (slot p j)
  change μ.map (code ∘ ⇑(useMap U j ^ slot p j)) = μ.map code
  rw [← Measure.map_map hc hp.measurable,hp.map_eq]

theorem tensor_point {f : Tests ι K} (hf : ∀ i, BM (f i)) (p : PairTimes ι) :
    tensorValue f (pointLaw hu hc p) = values μ U univ (fun i x => f i (code x)) p := by
  exact integral_map (observed_meas hu hc p).aemeasurable
    (univ.measurable_prod fun i _ => (hf i).1.comp (measurable_pi_apply i)).aestronglyMeasurable

variable [TopologicalSpace K] [TopologicalSpace.MetrizableSpace K] [BorelSpace K]
  [SecondCountableTopology K] [CompactSpace K]
  {θ : ProbabilityMeasure (Slots ι → K)}

/-- A nonzero test on one individual law controls actual layouts for any
subsequent uniform approximation, under the original doubled sampling law. -/
theorem Occurs.sampled_return (hk : Occurs (fun n => twice (ρ n)) u (pointLaw hu hc) θ)
    (hl : ∀ n, Law (ρ n)) (hu' : (u : Filter ℕ) ≤ atTop)
    {f : Tests ι K} (hf : ∀ i, BM (f i)) (hn : tensorValue f θ ≠ 0)
    {H : PairTimes ι → ℂ}
    (ha : ∀ p, ‖H p - values μ U univ (fun i x => f i (code x)) p‖ ≤ ‖tensorValue f θ‖ / 4) :
    Joint.Strip.Positive (fun n => mass (twice (ρ n)) {p | ‖tensorValue f θ‖ / 4 < ‖H p‖}) := by
  haveI : IsProbabilityMeasure (μ.map code) := isProbabilityMeasure_map hc.aemeasurable
  obtain ⟨c,hc',he⟩ := hk.tensor_return (m := μ.map code)
    (fun n => double_prob (q := ρ n) (hl n)) hk.marginal pointLaw.sides hf hn
  refine ⟨c,hc',(he.frequently.filter_mono hu').mono fun n h => h H ?_⟩
  exact fun p => by rw [tensor_point hf p]; exact ha p

/-- An explicit direct return with no perturbation. -/
theorem Occurs.actual_layouts (hk : Occurs (fun n => twice (ρ n)) u (pointLaw hu hc) θ)
    (hl : ∀ n, Law (ρ n)) (hu' : (u : Filter ℕ) ≤ atTop)
    {f : Tests ι K} (hf : ∀ i, BM (f i)) (hn : tensorValue f θ ≠ 0) :
    Joint.Strip.Positive (fun n => mass (twice (ρ n))
      {p | ‖tensorValue f θ‖ / 4 < ‖values μ U univ (fun i x => f i (code x)) p‖}) := by
  apply hk.sampled_return hl hu' hf hn
  intro p
  rw [sub_self,norm_zero]
  positivity

end Dynamics.JointRotation.Join
