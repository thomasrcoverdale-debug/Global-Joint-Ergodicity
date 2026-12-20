import Dynamics.JJoinDisplace
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Function.L2Space

/-! # A positive, summable observable on almost every label fibre
The counted law is an integral of sums of Dirac masses. Positivity and
summability hold simultaneously on every member of a typical list.
The test can be chosen on any sigma-finite space. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal
noncomputable section
namespace Dynamics.Joint.Strip.Labels.Names

variable {U Z H : Type} [MeasurableSpace U] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {μ : Measure U} {ξ : Measure Z} {K : Kernel U Z} {I : U → Type}
    {lab : ∀ u, I u → Z}

theorem counted {f : Z → ℝ} (h : Integrable f ξ)
    (law : K ∘ₘ μ = ξ) (rows : ∀ᵐ u ∂μ, K u = Measure.sum (fun i => Measure.dirac (lab u i)))
    {p : Z → Prop} (good : ∀ᵐ z ∂ξ, p z) :
    ∀ᵐ u ∂μ, (∀ i, p (lab u i)) ∧ Summable (fun i => f (lab u i)) := by
  rw [← law] at h good
  filter_upwards [rows, Measure.ae_ae_of_ae_comp good,
    Measure.ae_integrable_of_integrable_comp h] with u hu hp hi
  rw [hu] at hp hi
  constructor
  · intro i
    have he := (ae_mono (Measure.le_sum (fun i => Measure.dirac (lab u i)) i)) hp
    simpa using he
  · simpa using (hasSum_integral_measure hi).summable

omit [MeasurableSingletonClass Z] in
theorem positive_test (ξ : Measure Z) [SigmaFinite ξ] :
    ∃ f : Z → ℝ, Measurable f ∧ Integrable f ξ ∧ MemLp f 2 ξ ∧ ∀ z, 0 < f z ∧ f z ≤ 1 := by
  obtain ⟨g,pos,mg,hg⟩ := exists_pos_lintegral_lt_of_sigmaFinite ξ ENNReal.top_ne_zero
  let f : Z → ℝ := fun z => min (g z : ℝ) 1
  have mf : Measurable f := mg.coe_nnreal_real.min measurable_const
  have hf z : 0 < f z ∧ f z ≤ 1 :=
    ⟨lt_min (by exact_mod_cast pos z) one_pos,min_le_right _ _⟩
  have hint : Integrable f ξ := by
    refine ⟨mf.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    refine (lintegral_mono fun z => ?_).trans_lt hg
    rw [Real.norm_of_nonneg (hf z).1.le,← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (min_le_left _ _)
  refine ⟨f,mf,hint,?_,hf⟩
  rw [memLp_two_iff_integrable_sq_norm mf.aestronglyMeasurable]
  refine hint.mono' ((mf.norm.pow_const 2).aestronglyMeasurable) (ae_of_all _ fun z => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg (hf z).1.le]
  exact pow_le_of_le_one (hf z).1.le (hf z).2 (by decide)

end Dynamics.Joint.Strip.Labels.Names
