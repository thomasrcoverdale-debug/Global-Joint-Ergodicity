import Dynamics.JoinLaw

/-! Continuous tensor factorization determines the entire product law.
Approximate the sides of closed rectangles simultaneously. -/

open Filter MeasureTheory Topology Finset HasOuterApproxClosed
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join

variable {I K : Type} [Fintype I]
  [TopologicalSpace K] [TopologicalSpace.MetrizableSpace K]
  [MeasurableSpace K] [BorelSpace K]

private def smooth {F : Set K} (h : IsClosed F) (n : ℕ) (x : K) : ℝ :=
  h.apprSeq n x

omit [MeasurableSpace K] [BorelSpace K] in
private theorem cont {F : Set K} (h : IsClosed F) (n : ℕ) :
    Continuous (smooth h n) :=
  NNReal.continuous_coe.comp (h.apprSeq n).continuous

omit [MeasurableSpace K] [BorelSpace K] in
private theorem bd {F : Set K} (h : IsClosed F) (n : ℕ) (x : K) : ‖smooth h n x‖ ≤ 1 := by
  unfold smooth
  rw [Real.norm_of_nonneg (by positivity)]
  exact apprSeq_apply_le_one h n x

omit [MeasurableSpace K] [BorelSpace K] in
private theorem lim {F : Set K} (h : IsClosed F) (x : K) :
    Tendsto (fun n => smooth h n x) atTop (𝓝 (F.indicator (fun _ => (1:ℝ)) x)) := by
  have t := NNReal.continuous_coe.continuousAt.tendsto.comp
    (tendsto_pi_nhds.mp (tendsto_apprSeq h) x)
  by_cases hx : x ∈ F <;> simpa [smooth,Function.comp_def,hx] using t

private theorem single_lim (m : Measure K) [IsFiniteMeasure m] {F : Set K} (h : IsClosed F) :
    Tendsto (fun n => ∫ x, smooth h n x ∂m) atTop (𝓝 (m.real F)) := by
  have hl := tendsto_integral_of_dominated_convergence (μ := m) (F := smooth h)
    (f := F.indicator (fun _ => (1:ℝ))) (fun _ => 1)
    (fun n => (cont h n).aestronglyMeasurable) (integrable_const _)
    (fun n => ae_of_all _ (bd h n)) (ae_of_all _ (lim h))
  simpa [integral_indicator_const _ h.measurableSet] using hl

variable [SecondCountableTopology K]
private theorem rect_lim (ν : Measure (I → K)) [IsFiniteMeasure ν] {F : I → Set K}
    (h : ∀ i, IsClosed (F i)) :
    Tendsto (fun n => ∫ y, ∏ i, smooth (h i) n (y i) ∂ν) atTop
      (𝓝 (ν.real (Set.pi Set.univ F))) := by
  let R := Set.pi Set.univ F
  have hm : MeasurableSet R := MeasurableSet.pi Set.countable_univ (fun i _ => (h i).measurableSet)
  let T (n : ℕ) (y : I → K) := ∏ i, smooth (h i) n (y i)
  have ct (n) : Continuous (T n) :=
    continuous_finset_prod _ (fun i _ => (cont (h i) n).comp (continuous_apply i))
  have bound (n : ℕ) (y : I → K) : ‖T n y‖ ≤ 1 := by
    rw [show T n y = ∏ i, smooth (h i) n (y i) from rfl,norm_prod]
    exact prod_le_one (fun _ _ => norm_nonneg _) (fun i _ => bd _ _ _)
  have approx (y : I → K) :
      Tendsto (fun n => T n y) atTop (𝓝 (R.indicator (fun _ => (1:ℝ)) y)) := by
    have e : R.indicator (fun _ => (1:ℝ)) y =
        ∏ i, (F i).indicator (fun _ => (1:ℝ)) (y i) := by
      by_cases hy : y ∈ R
      · rw [Set.indicator_of_mem hy]
        exact (prod_eq_one fun i _ => Set.indicator_of_mem (hy i (Set.mem_univ _)) _).symm
      rw [Set.indicator_of_not_mem hy]
      have he : ¬ ∀ i, y i ∈ F i := fun h' => hy (fun i _ => h' i)
      obtain ⟨i,hi⟩ := not_forall.mp he
      exact (prod_eq_zero (mem_univ i) (Set.indicator_of_not_mem hi _)).symm
    rw [e]
    exact tendsto_finset_prod _ (fun i _ => lim (h i) _)
  have hl := tendsto_integral_of_dominated_convergence (μ := ν) (F := T)
    (f := R.indicator (fun _ => (1:ℝ))) (fun _ => 1)
    (fun n => (ct n).aestronglyMeasurable) (integrable_const _)
    (fun n => ae_of_all _ (bound n)) (ae_of_all _ approx)
  simpa [integral_indicator_const _ hm] using hl

theorem product_law {m : Measure K} [IsFiniteMeasure m]
    {ν : Measure (I → K)} [IsFiniteMeasure ν]
    (h : ∀ f : I → K → ℂ, (∀ i, Continuous (f i)) →
      (∫ y, ∏ i, f i (y i) ∂ν) = ∏ i, ∫ x, f i x ∂m) :
    ν = Measure.pi (fun _ => m) := by
  have r (f : I → K → ℝ) (hf : ∀ i, Continuous (f i)) :
      (∫ y, ∏ i, f i (y i) ∂ν) = ∏ i, ∫ x, f i x ∂m := by
    have he := h (fun i x => (f i x : ℂ)) (fun i => Complex.continuous_ofReal.comp (hf i))
    simp only [← Complex.ofReal_prod,integral_complex_ofReal] at he
    exact Complex.ofReal_injective he
  symm
  refine Measure.pi_eq_generateFrom (C := fun _ : I => {s : Set K | IsClosed s})
    (fun i => by rw [BorelSpace.measurable_eq (α := K),borel_eq_generateFrom_isClosed])
    (fun _ => isPiSystem_isClosed)
    (fun _ => ⟨fun _ => Set.univ,fun _ => isClosed_univ,fun _ => measure_lt_top _ _,Set.iUnion_const _⟩) ?_
  intro F hF
  change ∀ i, IsClosed (F i) at hF
  have he : ν.real (Set.pi Set.univ F) = ∏ i, m.real (F i) := by
    refine tendsto_nhds_unique (rect_lim ν hF)
      ((tendsto_finset_prod univ (fun i _ => single_lim m (hF i))).congr fun n => ?_)
    exact (r (fun i => smooth (hF i) n) (fun i => cont _ _)).symm
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
    (ENNReal.prod_lt_top (fun _ _ => measure_lt_top _ _)).ne,ENNReal.toReal_prod]
  exact he


variable {ι X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ} {u : Ultrafilter ℕ}
  [CompactSpace K] {code : X → K}
  {ν : Measure (Slots ι → K)} [IsProbabilityMeasure ν]

/-- Equality as measures, including all measurable tests on a proper face. -/
theorem GraphLimit.proper_law (hg : GraphLimit μ U ρ u code ν) (hc : Measurable code)
    (hu : (u : Filter ℕ) ≤ atTop) {s : Finset (Slots ι)}
    (hs : Independent μ U ρ atTop s) :
    ν.map (fun y (j : s) => y j.val) = Measure.pi (fun _ : s => μ.map code) := by
  apply product_law
  intro f hf
  let g (j : Slots ι) := if h : j ∈ s then f ⟨j,h⟩ else fun _ => (0:ℂ)
  have co (j) : Continuous (g j) := by
    unfold g
    split
    · exact hf _
    exact continuous_const
  have me : Measurable (fun y : Slots ι → K => fun j : s => y j.val) :=
    measurable_pi_lambda _ fun j => measurable_pi_apply _
  have hy : Continuous (fun y : s → K => ∏ j : s, f j (y j)) :=
    continuous_finset_prod _ (fun j _ => (hf j).comp (continuous_apply j))
  have hi (j) : (∫ x, f j x ∂μ.map code) = ∫ x, f j (code x) ∂μ :=
    integral_map hc.aemeasurable (hf j).aestronglyMeasurable
  rw [integral_map me.aemeasurable hy.aestronglyMeasurable]
  simp_rw [hi]
  have h := hg.product hc hu hs g co
  simp_rw [← prod_coe_sort s] at h
  simpa [g] using h

end Dynamics.JointRotation.Join
