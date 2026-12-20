import Dynamics.FourthPhase

/-!
# Countable charts for exact lines

An L¹ ball of radius one third around a test contains no orthogonal
pair of unimodular functions. Requiring the pairing against the test
to be nonnegative real fixes the phase. All tests are scalar kernel
integrals, so membership in the chart is jointly measurable.
-/
open MeasureTheory ProbabilityTheory Filter
open scoped Classical InnerProductSpace ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation.Join

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 750000

variable {K Q : Type} [MeasurableSpace K] [MeasurableSpace Q]
  {μ : Measure K} {F : ℕ → K → ℂ} {f g : K → ℂ} {n : ℕ}

def PhaseChart (μ : Measure K) (F : ℕ → K → ℂ) (n : ℕ) (f : K → ℂ) : Prop :=
  (∫ x, ‖f x - F n x‖ ∂μ) < 1 / 3 ∧
    (∫ x, ⟪F n x,f x⟫_ℂ ∂μ) = (↑‖∫ x, ⟪F n x,f x⟫_ℂ ∂μ‖ : ℂ)

private theorem chart_bm (hf : Measurable f) (uf : ∀ x, ‖f x‖ = 1) : BM f :=
  ⟨hf,1,zero_le_one,fun x => (uf x).le⟩

variable [IsProbabilityMeasure μ]

private theorem coefficient_dist (hg : BM g) (hf : Measurable f) (uf : ∀ x, ‖f x‖ = 1) :
    ‖(∫ x, ⟪g x,f x⟫_ℂ ∂μ) - 1‖ ≤ ∫ x, ‖f x - g x‖ ∂μ := by
  have bf := chart_bm hf uf
  have h : (∫ x, ⟪f x,f x⟫_ℂ ∂μ) = 1 := by
    simp_rw [inner_self_eq_norm_sq_to_K,uf]
    simp
  rw [← h,← integral_sub (bounded_scalar_pair hg bf).int (bounded_scalar_pair bf bf).int]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono_of_nonneg (ae_of_all _ fun x => norm_nonneg _) (bf.sub hg).int.norm ?_)
  refine ae_of_all _ fun x => ?_
  dsimp only
  rw [← inner_sub_left]
  simpa only [uf,mul_one,norm_sub_rev (g x)] using norm_inner_le_norm (g x - f x) (f x)

/-- Rotate the function so the pairing against a sufficiently close
test is positive. The resulting phase adjustment keeps the function
in the larger L¹ ball. -/
theorem phaseChart_exists (hF : ∀ n, BM (F n))
    (dense : ∀ a : K → ℂ, BM a → ∀ ε : ℝ, 0 < ε → ∃ n, (∫ x, ‖a x - F n x‖ ∂μ) < ε)
    (hf : Measurable f) (uf : ∀ x, ‖f x‖ = 1) :
    ∃ (n : ℕ) (c : ℂ), ‖c‖ = 1 ∧ PhaseChart μ F n (fun x => c * f x) := by
  have bf := chart_bm hf uf
  obtain ⟨n,hn⟩ := dense f bf (1 / 12) (by norm_num)
  let z := ∫ x, ⟪F n x,f x⟫_ℂ ∂μ
  have intf : Integrable (fun x => ‖f x - F n x‖) μ := (bf.sub (hF n)).int.norm
  have hz : ‖z - 1‖ < 1 / 12 := (coefficient_dist (hF n) hf uf).trans_lt hn
  have nz : z ≠ 0 := by
    intro e
    rw [e] at hz
    norm_num at hz
  let c : ℂ := (‖z‖ : ℂ) / z
  have uc : ‖c‖ = 1 := by
    unfold c
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
    exact div_self (norm_ne_zero_iff.mpr nz)
  have cz : c * z = (‖z‖ : ℂ) := div_mul_cancel₀ _ nz
  have near : ‖c - 1‖ < 1 / 6 := by
    have h₁ : ‖c - c * z‖ = ‖z - 1‖ := by
      rw [show c - c * z = c * (1 - z) by ring,norm_mul,uc,one_mul,norm_sub_rev]
    have h₂ : ‖c * z - 1‖ ≤ ‖z - 1‖ := by
      rw [cz,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
      simpa only [norm_one] using abs_norm_sub_norm_le z 1
    linarith [norm_sub_le_norm_sub_add_norm_sub c (c * z) 1]
  refine ⟨n,c,uc,?_,?_⟩
  · calc
      _ ≤ ∫ x, ‖c - 1‖ + ‖f x - F n x‖ ∂μ := by
        refine integral_mono_of_nonneg (ae_of_all _ fun x => norm_nonneg _)
          ((integrable_const _).add (bf.sub (hF n)).int.norm) ?_
        refine ae_of_all _ fun x => ?_
        have he : ‖c * f x - f x‖ = ‖c - 1‖ := by
          rw [show c * f x - f x = (c - 1) * f x by ring,norm_mul,uf,mul_one]
        exact (norm_sub_le_norm_sub_add_norm_sub _ (f x) _).trans (le_of_eq (by rw [he]))
      _ < 1 / 3 := by
        rw [integral_add (integrable_const _) intf,
          integral_const,show μ.real Set.univ = 1 by simp,one_smul]
        linarith
  · have e : (∫ x, ⟪F n x,c * f x⟫_ℂ ∂μ) = c * z := by
      unfold z
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun x => inner_smul_right _ _ _)
    rw [e,norm_mul,uc,one_mul,cz]

/-- Within one chart the orthogonal alternative is impossible, and
the nonzero common pairing forces the scalar to be one. -/
theorem phaseChart_unique (hF : ∀ n, BM (F n))
    (hf : Measurable f) (uf : ∀ x, ‖f x‖ = 1) (hg : Measurable g) (ug : ∀ x, ‖g x‖ = 1)
    (cf : PhaseChart μ F n f) (cg : PhaseChart μ F n g)
    (dich : (∫ x, ⟪f x,g x⟫_ℂ ∂μ) = 0 ∨ ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ᵐ x ∂μ, g x = c * f x) :
    f =ᵐ[μ] g := by
  have bf := chart_bm hf uf
  have bg := chart_bm hg ug
  rcases dich with ort | ⟨c,hc,eq⟩
  · have h := coefficient_dist (μ := μ) bf hg ug
    rw [ort,zero_sub,norm_neg,norm_one] at h
    have tri : (∫ x, ‖g x - f x‖ ∂μ) ≤
        (∫ x, ‖g x - F n x‖ ∂μ) + (∫ x, ‖f x - F n x‖ ∂μ) := by
      have intf : Integrable (fun x => ‖f x - F n x‖) μ := (bf.sub (hF n)).int.norm
      have intg : Integrable (fun x => ‖g x - F n x‖) μ := (bg.sub (hF n)).int.norm
      rw [← integral_add intg intf]
      refine integral_mono (bg.sub bf).int.norm
        (intg.add intf) (fun x => ?_)
      rw [norm_sub_rev (f x)]
      exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    linarith [cf.1,cg.1]
  · let z := ∫ x, ⟪F n x,f x⟫_ℂ ∂μ
    have nz : z ≠ 0 := by
      have h : ‖z - 1‖ < 1 / 3 := (coefficient_dist (hF n) hf uf).trans_lt cf.1
      intro e
      rw [e] at h
      norm_num at h
    have e : (∫ x, ⟪F n x,g x⟫_ℂ ∂μ) = c * z := by
      unfold z
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [eq] with x hx
      rw [hx]
      exact inner_smul_right _ _ _
    have cc : c * z = (1 : ℂ) * z := by
      have cg' := cg.2
      rw [e,norm_mul,hc,one_mul] at cg'
      rw [one_mul,cg']
      exact cf.2.symm
    have one := mul_right_cancel₀ nz cc
    filter_upwards [eq] with x hx
    rw [hx,one,one_mul]

theorem phaseChart_meas (κ : Kernel Q K) [IsMarkovKernel κ] (hF : ∀ n, BM (F n))
    {p : Q → ℕ} {f : Q → K → ℂ} (hp : Measurable p) (hf : Measurable (Function.uncurry f)) :
    MeasurableSet {q | PhaseChart (κ q) F (p q) (f q)} := by
  have m : Measurable (fun z : K × ℕ => F z.2 z.1) :=
    measurable_from_prod_countable fun n => (hF n).1
  let G := fun z : Q × K => F (p z.1) z.2
  have mG : Measurable G := m.comp (measurable_snd.prodMk (hp.comp measurable_fst))
  have mi : Measurable fun z : Q × K => ⟪G z, Function.uncurry f z⟫_ℂ := by
    simp only [RCLike.inner_apply]
    exact hf.mul (Complex.conjCLE.continuous.measurable.comp mG)
  have md := ((hf.sub mG).norm.stronglyMeasurable.integral_kernel_prod_right'
    (κ := κ)).measurable
  have mz := (mi.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable
  exact (measurableSet_lt md measurable_const).inter
    (measurableSet_eq_fun mz (Complex.continuous_ofReal.measurable.comp mz.norm))

end Dynamics.JointRotation.Join
