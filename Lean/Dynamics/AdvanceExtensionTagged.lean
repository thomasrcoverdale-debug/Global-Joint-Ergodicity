import Dynamics.AdvanceExtensionOrdered
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! Identification of the joint law of the earlier graph and the observed
planes. Continuous tensor identities determine the full Borel law. -/
open MeasureTheory Filter Topology TopologicalSpace HasOuterApproxClosed ProbabilityTheory
open scoped Classical
noncomputable section

namespace Dynamics.JointRotation.Join.Ordered

variable {A B I : Type} [Fintype I] [TopologicalSpace A] [MetrizableSpace A]
  [MeasurableSpace A] [BorelSpace A] [TopologicalSpace B] [MetrizableSpace B]
  [MeasurableSpace B] [BorelSpace B]

private def test {S : Set A} (h : IsClosed S) (n : ℕ) (x : A) : ℝ := h.apprSeq n x

omit [MeasurableSpace A] [BorelSpace A] in
private theorem test_cont {S : Set A} (h : IsClosed S) (n : ℕ) :
    Continuous (test h n) := NNReal.continuous_coe.comp (h.apprSeq n).continuous

omit [MeasurableSpace A] [BorelSpace A] in
private theorem test_bd {S : Set A} (h : IsClosed S) (n : ℕ) (x : A) :
    ‖test h n x‖ ≤ 1 := by
  unfold test
  rw [Real.norm_of_nonneg (by positivity)]
  exact apprSeq_apply_le_one h n x

omit [MeasurableSpace A] [BorelSpace A] in
private theorem test_limit {S : Set A} (h : IsClosed S) (x : A) :
    Tendsto (fun n => test h n x) atTop (𝓝 (S.indicator (fun _ => (1:ℝ)) x)) := by
  have t := NNReal.continuous_coe.continuousAt.tendsto.comp
    (tendsto_pi_nhds.mp (tendsto_apprSeq h) x)
  by_cases hx : x ∈ S <;> simpa [test,Function.comp_def,hx] using t

theorem weak_measurable [CompactSpace A] [MeasurableSpace (ProbabilityMeasure A)]
    [BorelSpace (ProbabilityMeasure A)] :
    Measurable (fun θ : ProbabilityMeasure A => (θ : Measure A)) := by
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    (by rw [BorelSpace.measurable_eq (α := A),borel_eq_generateFrom_isClosed])
    isPiSystem_isClosed (fun S hS => ?_)
  let f (n : ℕ) (θ : ProbabilityMeasure A) := ∫ x, test hS n x ∂(θ : Measure A)
  have hf (n) : Measurable (f n) := by
    have t := continuous_law_test (Complex.continuous_ofReal.comp (test_cont hS n))
    simp only [Function.comp_def,integral_complex_ofReal] at t
    exact (Complex.continuous_re.comp t).measurable
  have ht : Measurable (fun θ : ProbabilityMeasure A => (θ : Measure A).real S) := by
    refine measurable_of_tendsto_metrizable hf (tendsto_pi_nhds.mpr fun θ => ?_)
    have hm := tendsto_integral_of_dominated_convergence (μ := (θ : Measure A))
      (F := test hS) (f := S.indicator (fun _ => (1:ℝ))) (fun _ => 1)
      (fun n => (test_cont hS n).aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ (test_bd hS n)) (ae_of_all _ (test_limit hS))
    change IsClosed S at hS
    simpa [f,integral_indicator_const _ hS.measurableSet] using hm
  simpa only [Measure.real_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] using ht.ennreal_ofReal

private theorem tagged_limit (m : Measure (A × (I → B))) [IsFiniteMeasure m]
    {S : Set A} (hS : IsClosed S) {T : I → Set B} (hT : ∀ i, IsClosed (T i)) :
    Tendsto (fun n => ∫ z, test hS n z.1 * ∏ i, test (hT i) n (z.2 i) ∂m)
      atTop (𝓝 (m.real (S ×ˢ Set.pi Set.univ T))) := by
  let R := S ×ˢ Set.pi Set.univ T
  have hm : MeasurableSet R := hS.measurableSet.prod
    (MeasurableSet.pi Set.countable_univ (fun i _ => (hT i).measurableSet))
  let F (n : ℕ) (z : A × (I → B)) := test hS n z.1 * ∏ i, test (hT i) n (z.2 i)
  have hf (n) : Measurable (F n) := ((test_cont _ _).measurable.comp measurable_fst).mul
    (Finset.univ.measurable_prod fun i _ =>
      (test_cont _ _).measurable.comp ((measurable_pi_apply i).comp measurable_snd))
  have hb (n z) : ‖F n z‖ ≤ 1 := by
    unfold F
    rw [norm_mul,norm_prod]
    exact mul_le_one₀ (test_bd _ _ _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
      (Finset.prod_le_one (fun _ _ => norm_nonneg _) fun _ _ => test_bd _ _ _)
  have ht (z) : Tendsto (fun n => F n z) atTop (𝓝 (R.indicator (fun _ => (1:ℝ)) z)) := by
    have e : R.indicator (fun _ => (1:ℝ)) z =
        S.indicator (fun _ => (1:ℝ)) z.1 * ∏ i, (T i).indicator (fun _ => (1:ℝ)) (z.2 i) := by
      by_cases hz : z ∈ R
      · rw [Set.indicator_of_mem hz,Set.indicator_of_mem hz.1,one_mul]
        exact (Finset.prod_eq_one fun i _ => Set.indicator_of_mem (hz.2 i (Set.mem_univ _)) _).symm
      rw [Set.indicator_of_not_mem hz]
      by_cases h : z.1 ∈ S
      · have hn : ¬ ∀ i, z.2 i ∈ T i := fun hx => hz ⟨h,fun i _ => hx i⟩
        obtain ⟨i,hi⟩ := not_forall.mp hn
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_not_mem hi _),mul_zero]
      rw [Set.indicator_of_not_mem h,zero_mul]
    rw [e]
    exact (test_limit hS z.1).mul (tendsto_finset_prod _ fun i _ => test_limit (hT i) _)
  have hl := tendsto_integral_of_dominated_convergence (μ := m) (F := F)
    (f := R.indicator (fun _ => (1:ℝ))) (fun _ => 1)
    (fun n => (hf n).aestronglyMeasurable) (integrable_const _)
    (fun n => ae_of_all _ (hb n)) (ae_of_all _ ht)
  simpa [F,integral_indicator_const _ hm] using hl

theorem tagged_ext {m n : Measure (A × (I → B))} [IsFiniteMeasure m] [IsFiniteMeasure n]
    (h : ∀ φ : A → ℂ, Continuous φ → ∀ F : I → B → ℂ, (∀ i, Continuous (F i)) →
      (∫ z, φ z.1 * ∏ i, F i (z.2 i) ∂m) = ∫ z, φ z.1 * ∏ i, F i (z.2 i) ∂n) : m = n := by
  have c : IsCountablySpanning {S : Set A | IsClosed S} :=
    ⟨fun _ => Set.univ,fun _ => isClosed_univ,Set.iUnion_const _⟩
  have e : ∀ _ : I, IsCountablySpanning {T : Set B | IsClosed T} :=
    fun _ => ⟨fun _ => Set.univ,fun _ => isClosed_univ,Set.iUnion_const _⟩
  have ga : MeasurableSpace.generateFrom {S : Set A | IsClosed S} = ‹MeasurableSpace A› := by
    rw [BorelSpace.measurable_eq (α := A),borel_eq_generateFrom_isClosed]
  have gb : MeasurableSpace.generateFrom {T : Set B | IsClosed T} = ‹MeasurableSpace B› := by
    rw [BorelSpace.measurable_eq (α := B),borel_eq_generateFrom_isClosed]
  obtain ⟨W,hW,hw⟩ := c.prod (IsCountablySpanning.pi e)
  refine Measure.ext_of_generateFrom_of_iUnion _ W
    (generateFrom_eq_prod ga (generateFrom_eq_pi (fun _ => gb) e) c (IsCountablySpanning.pi e)).symm
    (isPiSystem_isClosed.prod (IsPiSystem.pi fun _ => isPiSystem_isClosed))
    hw hW (fun _ => measure_ne_top _ _) ?_
  rintro _ ⟨S,hS,_,⟨T,hT,rfl⟩,rfl⟩
  rw [Set.mem_univ_pi] at hT
  change ∀ i, IsClosed (T i) at hT
  change IsClosed S at hS
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  refine tendsto_nhds_unique (tagged_limit m hS hT) ((tagged_limit n hS hT).congr fun k => ?_)
  have hh := h _ (Complex.continuous_ofReal.comp (test_cont hS k))
    _ (fun i => Complex.continuous_ofReal.comp (test_cont (hT i) k))
  simp only [Function.comp_def,← Complex.ofReal_prod,← Complex.ofReal_mul,integral_complex_ofReal] at hh
  exact Complex.ofReal_injective hh.symm

end Dynamics.JointRotation.Join.Ordered
