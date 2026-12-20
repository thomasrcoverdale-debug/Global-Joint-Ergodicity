import Dynamics.SixthIsolateRows
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-! # Density rows and continuous observations of the name
Bounded domination of a row by counting measure gives an actual
square-integrable vector. Its scalar products recover transition averages. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal
noncomputable section
namespace Dynamics.Joint.Strip.Labels.Names

variable {U Z H : Type} [MeasurableSpace U] [MeasurableSpace Z]
    {μ : Measure U} {ξ : Measure Z} {K : Kernel U Z} {I : U → Type}
    {lab : ∀ u, I u → Z}

open scoped InnerProductSpace
variable [SigmaFinite ξ] {P : Kernel Z Z} [IsMarkovKernel P]

theorem readable [MetricSpace H] (r : H → Lp ℂ 2 ξ) (hr : Continuous r) (name : Z → H)
    (ac : ∀ᵐ z ∂ξ, P z ≪ ξ)
    (rows : ∀ᵐ z ∂ξ, ∀ᵐ y ∂ξ, r (name z) y = (((P z).rnDeriv ξ y).toReal : ℂ))
    (f : Z → ℝ) (_mf : Measurable f) (hf : MemLp f 2 ξ) :
    ∃ h : H → ℝ, Continuous h ∧ ∀ᵐ z ∂ξ, h (name z) = ∫ y, f y ∂P z := by
  have g : MemLp (fun y => (f y : ℂ)) 2 ξ := hf.ofReal
  let v := g.toLp _
  refine ⟨fun a => (⟪r a,v⟫_ℂ).re,Complex.continuous_re.comp (hr.inner continuous_const),?_⟩
  filter_upwards [rows,ac] with z hz hz'
  have he : ⟪r (name z),v⟫_ℂ = ((∫ y, f y ∂P z : ℝ) : ℂ) := by
    rw [L2.inner_def,← integral_complex_ofReal,← integral_rnDeriv_smul hz']
    refine integral_congr_ae ?_
    filter_upwards [hz,g.coeFn_toLp] with y hy hy'
    change ⟪r (name z) y,g.toLp _ y⟫_ℂ = _
    rw [RCLike.inner_apply,hy,hy']
    simp [Complex.real_smul,mul_comm]
  rw [he,Complex.ofReal_re]

theorem density_le {ν : Measure Z} {c : ℝ≥0∞} (bound : ν ≤ c • ξ) :
    ∀ᵐ y ∂ξ, ν.rnDeriv ξ y ≤ c := by
  refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (ν.measurable_rnDeriv ξ) fun s _ _ => ?_
  rw [setLIntegral_const]
  exact (Measure.setLIntegral_rnDeriv_le s).trans (bound s)

theorem density_mem {ν : Measure Z} [IsFiniteMeasure ν] {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (bound : ν ≤ c • ξ) :
    MemLp (fun y => ((ν.rnDeriv ξ y).toReal : ℂ)) 2 ξ := by
  suffices MemLp (fun y => (ν.rnDeriv ξ y).toReal) 2 ξ from this.ofReal
  have hi := integrable_toReal_of_lintegral_ne_top (μ := ξ)
    (Measure.measurable_rnDeriv ν ξ).aemeasurable
    ((Measure.lintegral_rnDeriv_le (μ := ν) (ν := ξ)).trans_lt (measure_lt_top _ _)).ne
  rw [memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable]
  refine (hi.const_mul c.toReal).mono' ((hi.aemeasurable.norm.pow_const 2).aestronglyMeasurable) ?_
  filter_upwards [density_le bound] with y hy
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg ENNReal.toReal_nonneg,sq]
  exact mul_le_mul_of_nonneg_right (ENNReal.toReal_mono hc hy) ENNReal.toReal_nonneg

end Dynamics.Joint.Strip.Labels.Names
