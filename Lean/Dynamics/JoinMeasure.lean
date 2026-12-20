import Dynamics.JoinCenter
import Dynamics.JSpecCompact

/-! Actual probability measures at the compact observation level.
We retain every bounded measurable test on the original system through
its evaluation in the same ultrafilter. -/

open Filter MeasureTheory Topology Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join

variable {ι X K : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ}
  [TopologicalSpace K] [T2Space K] [CompactSpace K] [SecondCountableTopology K]
  [MeasurableSpace K] [BorelSpace K]

theorem probability_limit (ν : ℕ → Measure K) [∀ n, IsProbabilityMeasure (ν n)]
    (u : Ultrafilter ℕ) : ∃ η : Measure K, IsProbabilityMeasure η ∧
    ∀ F : K → ℂ, Continuous F →
      Tendsto (fun n => ∫ x, F x ∂ν n) (u : Filter ℕ) (𝓝 (∫ x, F x ∂η)) := by
  obtain ⟨η,hfin,lim⟩ := weak_limit_real ν (fun _ => by simp) u
  have ht := lim (fun _ => 1) continuous_const
  have hv : η.real Set.univ = 1 := by
    simpa using (show ∫ _x, (1:ℝ) ∂η = 1 from
      tendsto_nhds_unique ht (by simp))
  have hmass : IsProbabilityMeasure η := by
    constructor
    rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.one_ne_top,
      ENNReal.toReal_one]
    exact hv
  refine ⟨η,hmass,fun F hF => ?_⟩
  have hint (m : Measure K) [IsFiniteMeasure m] : Integrable F m :=
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have er (m : Measure K) [IsFiniteMeasure m] :
      (∫ x, (F x).re ∂m) = (∫ x, F x ∂m).re := integral_re (hint m)
  have ei (m : Measure K) [IsFiniteMeasure m] :
      (∫ x, (F x).im ∂m) = (∫ x, F x ∂m).im := integral_im (hint m)
  have hr := lim _ (Complex.continuous_re.comp hF)
  have hi := lim _ (Complex.continuous_im.comp hF)
  simp only [Function.comp_def,er,ei] at hr hi
  have hc := (Complex.continuous_ofReal.continuousAt.tendsto.comp hr).add
    ((Complex.continuous_ofReal.continuousAt.tendsto.comp hi).mul_const Complex.I)
  simpa only [Function.comp_def,Complex.re_add_im] using hc

omit [TopologicalSpace K] [T2Space K] [CompactSpace K] [SecondCountableTopology K]
    [BorelSpace K] in
theorem mix_probability {A : Type} {q : A → ℝ} (hq : prob q) {g : A → X → K}
    (hg : ∀ p, Measurable (g p)) :
    IsProbabilityMeasure (Measure.sum (fun p => ENNReal.ofReal (q p) • μ.map (g p))) := by
  constructor
  rw [Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply,Measure.map_apply (hg _) MeasurableSet.univ,
    Set.preimage_univ,measure_univ,smul_eq_mul,mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg hq.1 hq.2.summable,hq.2.tsum_eq,ENNReal.ofReal_one]

theorem compact_mixture {A : Type} {q : ℕ → A → ℝ} (hq : ∀ n, prob (q n))
    {g : A → X → K} (hg : ∀ p, Measurable (g p)) (u : Ultrafilter ℕ) :
    ∃ η : Measure K, IsProbabilityMeasure η ∧ ∀ F : K → ℂ, Continuous F →
      Tendsto (fun n => expect (q n) (fun p => ∫ x, F (g p x) ∂μ))
        (u : Filter ℕ) (𝓝 (∫ x, F x ∂η)) := by
  let ν (n : ℕ) := Measure.sum (fun p => ENNReal.ofReal (q n p) • μ.map (g p))
  haveI hp (n : ℕ) : IsProbabilityMeasure (ν n) := mix_probability (hq n) hg
  obtain ⟨η,hη,ht⟩ := probability_limit ν u
  refine ⟨η,hη,fun F hF => (ht F hF).congr fun n => ?_⟩
  have hI : Integrable F (ν n) :=
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold ν
  rw [integral_sum_measure hI]
  refine tsum_congr fun p => ?_
  rw [integral_smul_measure,ENNReal.toReal_ofReal ((hq n).1 p),
    integral_map (hg p).aemeasurable hF.aestronglyMeasurable,Complex.real_smul]

def observed (U : ι → Equiv.Perm X) (code : X → K) (p : PairTimes ι)
    (x : X) (j : Slots ι) := code (graph U p x j)

omit [Fintype ι] [TopologicalSpace K] [T2Space K] [CompactSpace K] [SecondCountableTopology K] [BorelSpace K]
    [IsProbabilityMeasure μ] in
theorem observed_meas (hu : ∀ i, Pres μ (U i)) {code : X → K} (hc : Measurable code)
    (p : PairTimes ι) : Measurable (observed U code p) :=
  measurable_pi_lambda _ fun j => hc.comp ((preserve hu j) (slot p j)).measurable

/-- An averaged graph joining of compact codes for a general measurable
system. The observables can depend on all doubled slots at once. -/
def GraphLimit (μ : Measure X) (U : ι → Equiv.Perm X) (ρ : ℕ → Times ι → ℝ)
    (u : Ultrafilter ℕ) (code : X → K) (ν : Measure (Slots ι → K)) : Prop :=
  ∀ F : (Slots ι → K) → ℂ, Continuous F →
    Tendsto (fun n => expect (twice (ρ n)) (fun p => ∫ x, F (observed U code p x) ∂μ))
      (u : Filter ℕ) (𝓝 (∫ y, F y ∂ν))

theorem graph_limit (hl : ∀ n, Law (ρ n)) (hu : ∀ i, Pres μ (U i)) {code : X → K}
    (hc : Measurable code) (u : Ultrafilter ℕ) :
    ∃ ν : Measure (Slots ι → K), IsProbabilityMeasure ν ∧ GraphLimit μ U ρ u code ν :=
  compact_mixture (q := fun n => twice (ρ n)) (fun n => double_prob (q := ρ n) (hl n))
    (observed_meas hu hc) u

end Dynamics.JointRotation.Join
