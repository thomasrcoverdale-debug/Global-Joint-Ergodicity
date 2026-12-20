import Dynamics.AdvanceMarkedLaw
import Dynamics.JoinMeasure

/-! Compactness and continuous tests for the *individual* laws. -/

open Filter MeasureTheory Topology TopologicalSpace
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join

variable {K : Type} [TopologicalSpace K] [MeasurableSpace K] [MetrizableSpace K]
  [BorelSpace K] [SecondCountableTopology K] [CompactSpace K]

theorem compact_probabilities (K : Type) [TopologicalSpace K] [MeasurableSpace K]
    [MetrizableSpace K] [BorelSpace K] [SecondCountableTopology K] [CompactSpace K] :
    CompactSpace (ProbabilityMeasure K) := by
  letI : MetricSpace (ProbabilityMeasure K) := metrizableSpaceMetric _
  rw [← isCompact_univ_iff,UniformSpace.isCompact_iff_isSeqCompact]
  intro m _
  let u := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨η,hh,h⟩ := probability_limit (fun n => (m n : Measure K)) u
  have ht : Tendsto m (u : Filter ℕ) (𝓝 (⟨η,hh⟩ : ProbabilityMeasure K)) := by
    apply (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mpr
    exact fun f => h f f.continuous
  exact ⟨_,Set.mem_univ _,FirstCountableTopology.tendsto_subseq
    (ht.mapClusterPt.mono (Ultrafilter.of_le _))⟩

omit [MetrizableSpace K] [SecondCountableTopology K] in
theorem continuous_law_test {F : K → ℂ} (hF : Continuous F) :
    Continuous (fun θ : ProbabilityMeasure K => ∫ y, F y ∂(θ : Measure K)) := by
  rw [continuous_iff_continuousAt]
  intro θ
  let f := BoundedContinuousFunction.mkOfCompact (⟨F,hF⟩ : C(K,ℂ))
  exact (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp
    (tendsto_id : Tendsto id (𝓝 θ) (𝓝 θ)) f

/-- Weak Borel sigma algebra, fixed explicitly since the default measurable
space on probability measures is the one inherited from the Giry construction. -/
def NestedLimit {A : Type} (q : ℕ → A → ℝ) (u : Ultrafilter ℕ)
    (g : A → ProbabilityMeasure K) (b : Measure K) : Prop :=
  letI : MeasurableSpace (ProbabilityMeasure K) := borel _
  ∃ σ : Measure (ProbabilityMeasure K), IsProbabilityMeasure σ ∧
    (∀ G : ProbabilityMeasure K → ℂ, Continuous G →
      Tendsto (fun n => expect (q n) (fun p => G (g p))) (u : Filter ℕ)
        (𝓝 (∫ θ, G θ ∂σ))) ∧
    (∀ F : K → ℂ, Continuous F →
      (∫ θ, ∫ y, F y ∂(θ : Measure K) ∂σ) = ∫ y, F y ∂b) ∧
    ∀ᵐ θ ∂σ, Occurs q u g θ

/-- A distribution on individual laws whose barycenter is the given limit.
Both limits use the very same ultrafilter. -/
theorem nested_limit {A : Type} {q : ℕ → A → ℝ} (hq : ∀ n, prob (q n))
    (u : Ultrafilter ℕ) (g : A → ProbabilityMeasure K) {b : Measure K}
    (hb : ∀ F : K → ℂ, Continuous F →
      Tendsto (fun n => expect (q n) (fun p => ∫ y, F y ∂(g p : Measure K)))
        (u : Filter ℕ) (𝓝 (∫ y, F y ∂b))) : NestedLimit q u g b := by
  letI : CompactSpace (ProbabilityMeasure K) := compact_probabilities K
  letI : MetricSpace (ProbabilityMeasure K) := metrizableSpaceMetric _
  letI : MeasurableSpace (ProbabilityMeasure K) := borel _
  letI : BorelSpace (ProbabilityMeasure K) := ⟨rfl⟩
  letI : CompactSpace (ProbabilityMeasure (ProbabilityMeasure K)) :=
    compact_probabilities (ProbabilityMeasure K)
  obtain ⟨σ,hσ,ht,hs⟩ := layout_distribution hq u g
  exact ⟨σ,hσ,ht,fun F hF => tendsto_nhds_unique (ht _ (continuous_law_test hF)) (hb F hF),hs⟩

end Dynamics.JointRotation.Join
