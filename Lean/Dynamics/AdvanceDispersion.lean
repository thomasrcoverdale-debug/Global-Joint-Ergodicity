import Dynamics.AdvanceDifference
import Mathlib.MeasureTheory.Integral.Prod

/-! A two-shift Wiener estimate, including the choice of the shift laws. -/
open Filter MeasureTheory Topology Finset
open scoped ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation.Diagonal
open Dynamics.Joint.Strip
local instance measDiffuse : MeasurableSpace Circle := borel Circle
local instance borelDiffuse : BorelSpace Circle := ⟨rfl⟩

def interval (N : ℕ) (m : ℤ) : ℝ :=
  ∑ n ∈ range N, if m = (n:ℤ) then (N:ℝ)⁻¹ else 0

theorem interval_prob (N : ℕ) (hn : N ≠ 0) : prob (interval N) := by
  constructor
  · exact fun _ => sum_nonneg (fun _ _ => by split <;> positivity)
  · have h := hasSum_sum (s := range N) (fun n _ => hasSum_ite_eq (n:ℤ) (N:ℝ)⁻¹)
    rw [sum_const,card_range,nsmul_eq_mul,mul_inv_cancel₀ (by positivity)] at h
    exact h

def wave (z : Circle) (m : ℤ) := (z:ℂ)^m

theorem interval_fourier (N : ℕ) (z : Circle) :
    expect (interval N) (wave z) = (N:ℂ)⁻¹ * ∑ n ∈ range N, (z:ℂ)^n := by
  let u (n : ℕ) (m : ℤ) :=
    (((if m = (n:ℤ) then (N:ℝ)⁻¹ else 0):ℝ):ℂ) * wave z m
  have h (n : ℕ) : HasSum (u n) ((N:ℂ)⁻¹ * (z:ℂ)^n) := by
    have a := hasSum_single (f:=u n) (n:ℤ) (by intros m hm; simp [u,hm])
    simpa [u,wave] using a
  have e := (hasSum_sum (s := range N) (fun n _ => h n)).tsum_eq
  simpa only [expect,interval,Complex.ofReal_sum,sum_mul,u,mul_sum] using e

theorem interval_cancels {z : Circle} (hn : z ≠ 1) :
    Tendsto (fun N => expect (interval N) (wave z)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) ?_
    (tendsto_const_div_atTop_nhds_zero_nat (2 / ‖(z:ℂ) - 1‖))
  intro N
  rw [interval_fourier,geom_sum_eq (mt Circle.coe_eq_one.mp hn),norm_mul,norm_inv,
    Complex.norm_natCast,norm_div,mul_comm,← div_eq_mul_inv]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  exact (norm_sub_le _ _).trans (by simp; norm_num)

def corrWave (z : Circle) (p : ℤ × ℤ) := wave z p.1 * conj (wave z p.2)

theorem kernel (ν : Measure Circle) [IsFiniteMeasure ν] (p : ℤ × ℤ) :
    ((‖∫ z, corrWave z p ∂ν‖^2 : ℝ) : ℂ) =
      ∫ zw : Circle × Circle, corrWave (zw.1 * zw.2⁻¹) p ∂ν.prod ν := by
  rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,← integral_conj,← integral_prod_mul]
  refine integral_congr_ae (ae_of_all _ fun zw => ?_)
  simp only [corrWave,wave,Circle.coe_mul,Circle.coe_inv_eq_conj,mul_zpow,
    map_mul,map_zpow₀,starRingEnd_apply,star_star]
  ring

theorem shifted_kernel {q : ℤ → ℝ} (hq : prob q) (ν : Measure Circle) [IsFiniteMeasure ν] :
    (mean (twice q) (fun p => ‖∫ z, corrWave z p ∂ν‖^2) : ℂ) =
      ∫ zw : Circle × Circle, (↑(‖expect q (wave (zw.1 * zw.2⁻¹))‖^2 : ℝ) : ℂ) ∂ν.prod ν := by
  let F (p : ℤ × ℤ) (zw : Circle × Circle) := corrWave (zw.1 * zw.2⁻¹) p
  have hm (p) : Measurable (F p) := by
    have hc : Continuous (fun zw : Circle × Circle => zw.1 * zw.2⁻¹) :=
      continuous_fst.mul continuous_snd.inv
    have hh (k : ℤ) : Continuous (fun zw : Circle × Circle => wave (zw.1 * zw.2⁻¹) k) := by
      simp only [wave,← coe_pow]
      exact continuous_subtype_val.comp (hc.zpow k)
    exact ((hh p.1).mul (Complex.continuous_conj.comp (hh p.2))).measurable
  have hb (p zw) : ‖F p zw‖ ≤ 1 := by simp [F,corrWave,wave,norm_zpow]
  rw [← real_expect]
  simp_rw [kernel ν]
  rw [exchange (μ := ν.prod ν) (double_prob hq) F hm hb]
  refine integral_congr_ae (ae_of_all _ fun zw => ?_)
  let z := zw.1 * zw.2⁻¹
  have a (m : ℤ) : ‖wave z m‖ ≤ 1 := by simp [wave,norm_zpow]
  have b (m : ℤ) : ‖conj (wave z m)‖ ≤ 1 := by simpa using a m
  refine (product_expect hq (f := wave z) (g := fun m => conj (wave z m)) a b).trans ?_
  have e : expect q (fun m => conj (wave z m)) = conj (expect q (wave z)) := by
    simp only [expect,Complex.conj_tsum,map_mul,Complex.conj_ofReal]
  rw [e,Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem wiener (ν : Measure Circle) [IsFiniteMeasure ν] (hn : ∀ z, ν {z} = 0) :
    Tendsto (fun N => mean (twice (interval N)) (fun p => ‖∫ z, corrWave z p ∂ν‖^2))
      atTop (𝓝 0) := by
  let F (N : ℕ) (zw : Circle × Circle) : ℂ := ↑(‖expect (interval N) (wave (zw.1 * zw.2⁻¹))‖^2 : ℝ)
  have hm (N) : AEStronglyMeasurable (F N) (ν.prod ν) := by
    have hc : Continuous (fun zw : Circle × Circle => ((zw.1 * zw.2⁻¹ : Circle) : ℂ)) :=
      continuous_subtype_val.comp (show Continuous (fun zw : Circle × Circle => zw.1 * zw.2⁻¹)
        from continuous_fst.mul continuous_snd.inv)
    unfold F
    simp_rw [interval_fourier]
    exact (Complex.continuous_ofReal.comp
      ((continuous_const.mul (continuous_finset_sum _ (fun i _ => hc.pow i))).norm.pow 2)).aestronglyMeasurable
  have hb (N) : ∀ᵐ zw ∂ν.prod ν, ‖F N zw‖ ≤ 1 := by
    refine ae_of_all _ fun zw => ?_
    by_cases h : N = 0
    · simp [F,h,interval_fourier]
    unfold F
    rw [Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (norm_nonneg _)
      (bounded_sum (interval_prob N h) (f := wave (zw.1 * zw.2⁻¹))
        (C := 1) (fun m => by simp [wave,norm_zpow])).2
  have hne : ∀ᵐ zw : Circle × Circle ∂ν.prod ν, zw.1 ≠ zw.2 := by
    apply (Measure.ae_prod_iff_ae_ae (p := fun zw : Circle × Circle => zw.1 ≠ zw.2)
      (isClosed_eq (show Continuous (fun x : Circle × Circle => x.1) from continuous_fst) continuous_snd).measurableSet.compl).mpr
    exact ae_of_all _ fun z => by simpa [ae_iff,eq_comm] using hn z
  have ht : ∀ᵐ zw ∂ν.prod ν, Tendsto (fun N => F N zw) atTop (𝓝 0) := by
    filter_upwards [hne] with zw hz
    have e := interval_cancels (z := zw.1 * zw.2⁻¹) (mt mul_inv_eq_one.mp hz)
    simpa [F,Function.comp_def] using
      (Complex.continuous_ofReal.tendsto _).comp (e.norm.pow 2)
  have h := tendsto_integral_of_dominated_convergence (F := F) (f := fun _ => (0:ℂ))
    (fun _ => 1) hm (integrable_const _) hb ht
  rw [integral_zero] at h
  refine ((Complex.continuous_re.tendsto _).comp h).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  exact congrArg Complex.re (shifted_kernel (interval_prob N hN.ne') ν).symm

variable {X : Type} [MeasurableSpace X] {μ : Measure X} {T : Equiv.Perm X} {g : X → ℂ}

/-- The standard atomless spectral hypothesis, expressed in scalar moments. -/
def ContinuousSpectrum (μ : Measure X) (T : Equiv.Perm X) (g : X → ℂ) : Prop :=
  ∃ ν : Measure Circle, IsFiniteMeasure ν ∧ (∀ z, ν {z} = 0) ∧
    ∀ p, corr2 μ T T g g p = ∫ z, corrWave z p ∂ν

theorem ContinuousSpectrum.dispersed (h : ContinuousSpectrum μ T g) : Dispersed μ T g := by
  obtain ⟨ν,hν,hn,h⟩ := h
  intro ε hε
  obtain ⟨N,hN,hlt⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((wiener ν hn).eventually (gt_mem_nhds hε))).exists
  refine ⟨interval N,interval_prob N hN.ne',?_⟩
  change mean _ (fun p => ‖corr2 μ T T g g p‖^2) < ε
  simp_rw [h]
  exact hlt

end Dynamics.JointRotation.Diagonal
