import Dynamics.SixthIsolate

/-! # Isolated names from a stationary Markov row
A bounded real test is read by one continuous observable on the name
space. Applying the kernel to a strictly positive L¹ ∩ L² test gives
a single such observable working over every typical base point. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal
noncomputable section
namespace Dynamics.Joint.Strip.Labels.Names

variable {U Z H : Type} [MeasurableSpace U] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {μ : Measure U} {ξ : Measure Z} {K : Kernel U Z} {I : U → Type}
    {lab : ∀ u, I u → Z}

variable [MetricSpace H] {P : Kernel Z Z} [IsMarkovKernel P] {w : ∀ u, I u → H}
    {name : Z → H}

omit [MeasurableSingletonClass Z] in
theorem stationary [SigmaFinite ξ] (stat : P ∘ₘ ξ = ξ)
    (read : ∀ f : Z → ℝ, Measurable f → MemLp f 2 ξ →
      ∃ h : H → ℝ, Continuous h ∧ ∀ᵐ z ∂ξ, h (name z) = ∫ y, f y ∂P z) :
    ∃ h : H → ℝ, Continuous h ∧ Integrable (fun z => h (name z)) ξ ∧
      ∀ᵐ z ∂ξ, 0 < h (name z) ∧ h (name z) ≤ 1 := by
  obtain ⟨f,mf,hf,lf,pos⟩ := positive_test ξ
  obtain ⟨h,mh,eq⟩ := read f mf lf
  have hi : Integrable f (P ∘ₘ ξ) := by rw [stat]; exact hf
  refine ⟨h,mh,?_,?_⟩
  · apply (Measure.integrable_integral_norm_of_integrable_comp hi).congr
    filter_upwards [eq] with z hz
    rw [hz]
    exact integral_congr_ae (ae_of_all _ fun y => Real.norm_of_nonneg (pos y).1.le)
  · filter_upwards [eq,Measure.ae_integrable_of_integrable_comp hi] with z hz hz'
    rw [hz]
    constructor
    · rw [integral_pos_iff_support_of_nonneg (fun y => (pos y).1.le) hz']
      have su : Function.support f = Set.univ :=
        Set.eq_univ_of_forall fun y => (pos y).1.ne'
      simp [su]
    · simpa using integral_mono hz' (integrable_const (1:ℝ)) (fun y => (pos y).2)

theorem coordinate [SigmaFinite ξ] (stat : P ∘ₘ ξ = ξ)
    (law : K ∘ₘ μ = ξ) (rows : ∀ᵐ u ∂μ, K u = Measure.sum (fun i => Measure.dirac (lab u i)))
    (labels : ∀ᵐ u ∂μ, ∀ i, w u i = name (lab u i))
    (read : ∀ f : Z → ℝ, Measurable f → MemLp f 2 ξ →
      ∃ h : H → ℝ, Continuous h ∧ ∀ᵐ z ∂ξ, h (name z) = ∫ y, f y ∂P z) :
    ∃ h : H → ℝ, Continuous h ∧ ∀ᵐ u ∂μ, (∀ a, 0 < h (w u a)) ∧
      Summable (fun a => (h (w u a)) ^ 2) := by
  obtain ⟨h,mh,ih,ph⟩ := stationary stat read
  refine ⟨h,mh,?_⟩
  filter_upwards [labels,counted ih law rows ph] with u hu g
  simp_rw [hu]
  exact ⟨fun i => (g.1 i).1,Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
    (fun i => pow_le_of_le_one (g.1 i).1.le (g.1 i).2 two_ne_zero) g.2⟩

theorem isolation [SigmaFinite ξ] (stat : P ∘ₘ ξ = ξ)
    (law : K ∘ₘ μ = ξ) (rows : ∀ᵐ u ∂μ, K u = Measure.sum (fun i => Measure.dirac (lab u i)))
    (labels : ∀ᵐ u ∂μ, ∀ i, w u i = name (lab u i))
    (read : ∀ f : Z → ℝ, Measurable f → MemLp f 2 ξ →
      ∃ h : H → ℝ, Continuous h ∧ ∀ᵐ z ∂ξ, h (name z) = ∫ y, f y ∂P z) :
    ∀ᵐ u ∂μ, ∀ j, {i | w u i = w u j}.Finite ∧
      ∃ r > (0:ℝ), ∀ i, dist (w u i) (w u j) < r → w u i = w u j := by
  obtain ⟨h,mh,ae⟩ := coordinate stat law rows labels read
  filter_upwards [ae] with u hu using isolate (w u) h mh hu.1 hu.2

end Dynamics.Joint.Strip.Labels.Names
