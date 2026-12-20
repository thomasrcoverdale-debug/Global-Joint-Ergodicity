import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Dynamics.JJoinChoice
import Dynamics.JRotationDefs

/-!
An open-set transfer principle for the law of a random layout.
The support condition holds for all neighborhoods at a typical point,
so the neighborhood can be chosen after the point. The probability
lower bound is along the original ultrafilter, without changing it.
-/

open Filter MeasureTheory Topology TopologicalSpace
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join

variable {A K : Type} [TopologicalSpace K]

/-- Every neighborhood of this point is visited in positive mass along u.
The layouts need not be independent or have finite support. -/
def Occurs (q : ℕ → A → ℝ) (u : Ultrafilter ℕ) (g : A → K) (k : K) : Prop :=
  ∀ V ∈ 𝓝 k, ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in (u : Filter ℕ),
    c ≤ Joint.Strip.mass (q n) (g ⁻¹' V)

variable [MeasurableSpace K]

/-- The countable basis makes the null set independent of the open set. -/
theorem ae_positive_open [SecondCountableTopology K] (σ : Measure K) :
    ∀ᵐ k ∂σ, ∀ V : Set K, IsOpen V → k ∈ V → σ V ≠ 0 := by
  obtain ⟨B,hB,_,hbase⟩ := exists_countable_basis K
  letI : Countable B := hB.to_subtype
  have hall : ∀ᵐ k ∂σ, ∀ W : B, k ∈ W.val → σ W.val ≠ 0 := by
    apply ae_all_iff.mpr
    intro W
    by_cases hw : σ W.val = 0
    · have ha : ∀ᵐ k ∂σ, k ∉ W.val := by simpa [ae_iff] using hw
      exact ha.mono fun _ h h' => (h h').elim
    exact ae_of_all _ fun _ _ => hw
  filter_upwards [hall] with k hk V ho hv
  obtain ⟨W,hw,hm,hs⟩ := hbase.mem_nhds_iff.mp (ho.mem_nhds hv)
  exact fun hz => hk ⟨W,hw⟩ hm (measure_mono_null hs hz)

omit [TopologicalSpace K] in
private theorem atomic_probability {q : A → ℝ} (hq : (∀ a, 0 ≤ q a) ∧ HasSum q 1)
    (g : A → K) :
    IsProbabilityMeasure (Measure.sum fun a => ENNReal.ofReal (q a) • Measure.dirac (g a)) := by
  constructor
  rw [Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg hq.1 hq.2.summable,hq.2.tsum_eq,ENNReal.ofReal_one]

omit [TopologicalSpace K] in
private theorem atomic_mass {q : A → ℝ} (hq : (∀ a, 0 ≤ q a) ∧ HasSum q 1)
    (g : A → K) {V : Set K} (hv : MeasurableSet V) :
    (Measure.sum fun a => ENNReal.ofReal (q a) • Measure.dirac (g a)).real V =
      Joint.Strip.mass q (g ⁻¹' V) := by
  let f := (g ⁻¹' V).indicator (fun _ => (1:ℝ))
  have hf (a) : f a ∈ Set.Icc (0:ℝ) 1 := by
    by_cases h : a ∈ g ⁻¹' V <;> simp [f,h]
  have hn a := mul_nonneg (hq.1 a) (hf a).1
  have eq : (Measure.sum fun a => ENNReal.ofReal (q a) • Measure.dirac (g a)) V =
      ENNReal.ofReal (∑' a, q a * f a) := by
    rw [Measure.sum_apply _ hv, ENNReal.ofReal_tsum_of_nonneg hn (Joint.Strip.weighted hq hf).1]
    apply tsum_congr
    intro a
    rw [Measure.smul_apply,Measure.dirac_apply' _ hv]
    by_cases h : g a ∈ V <;> simp [f,h]
  rw [measureReal_def,eq,ENNReal.toReal_ofReal (tsum_nonneg hn)]
  rfl

variable [MetrizableSpace K] [BorelSpace K] [SecondCountableTopology K] [CompactSpace K]

/-- If the laws on a compact metrizable space have a weak ultralimit,
almost every point under that limit is seen in the original samples. -/
theorem layout_distribution [CompactSpace (ProbabilityMeasure K)]
    {q : ℕ → A → ℝ} (hq : ∀ n, (∀ a, 0 ≤ q n a) ∧ HasSum (q n) 1)
    (u : Ultrafilter ℕ) (g : A → K) :
    ∃ σ : Measure K, IsProbabilityMeasure σ ∧
      (∀ F : K → ℂ, Continuous F →
        Tendsto (fun n => ∑' a, (q n a : ℂ) * F (g a)) (u : Filter ℕ)
          (𝓝 (∫ k, F k ∂σ))) ∧
      ∀ᵐ k ∂σ, Occurs q u g k := by
  letI : MetricSpace K := metrizableSpaceMetric K
  let m (n : ℕ) : ProbabilityMeasure K := ⟨_,atomic_probability (hq n) g⟩
  obtain ⟨σ,_,hσ⟩ := isCompact_univ.ultrafilter_le_nhds'
    (Ultrafilter.map m u) (Ultrafilter.mem_map.mpr univ_mem)
  have ht : Tendsto m (u : Filter ℕ) (𝓝 σ) := hσ
  refine ⟨σ,by infer_instance,?_,?_⟩
  · intro F hF
    let f := BoundedContinuousFunction.mkOfCompact (⟨F,hF⟩ : C(K,ℂ))
    have h := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp ht f
    refine h.congr fun n => ?_
    have hi : Integrable F (m n : Measure K) :=
      hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    change (∫ k, F k ∂(Measure.sum fun a => ENNReal.ofReal (q n a) • Measure.dirac (g a))) = _
    rw [integral_sum_measure hi]
    apply tsum_congr
    intro a
    rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal ((hq n).1 a),Complex.real_smul]
  · filter_upwards [ae_positive_open (σ : Measure K)] with k hk V hv
    obtain ⟨W,hs,ho,hw⟩ := mem_nhds_iff.mp hv
    have htW := ProbabilityMeasure.le_liminf_measure_open_of_tendsto ht ho
    have hp := ENNReal.toReal_pos (hk W ho hw) (measure_ne_top _ _)
    let c := (σ : Measure K).real W / 2
    have hc : 0 < c := half_pos hp
    have hc' : ENNReal.ofReal c < (σ : Measure K) W :=
      (ENNReal.ofReal_lt_iff_lt_toReal hc.le (measure_ne_top _ _)).mpr (half_lt_self hp)
    refine ⟨c,hc,?_⟩
    filter_upwards [eventually_lt_of_lt_liminf (hc'.trans_le htW)] with n hn
    have hn' : c ≤ (m n : Measure K).real W :=
      ((ENNReal.ofReal_lt_iff_lt_toReal hc.le (measure_ne_top _ _)).mp hn).le
    refine hn'.trans ?_
    rw [show (m n : Measure K).real W = _ from atomic_mass (hq n) g ho.measurableSet]
    refine Joint.Strip.mass_mono (hq n) ?_ ?_
    · intro a
      by_cases h : a ∈ g ⁻¹' W <;> simp [h]
    · intro a ha
      by_cases h : a ∈ g ⁻¹' W
      · exact hs h
      rw [Set.indicator_of_not_mem h] at ha
      exact (lt_irrefl _ ha).elim

end Dynamics.JointRotation.Join
