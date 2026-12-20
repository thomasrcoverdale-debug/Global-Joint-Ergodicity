import Dynamics.JJoinReturn
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.Basic

/-! # Conditional relative square estimate for Lemma 8.3
Starting with one fixed typical conditional probability law and the
almost-everywhere conclusion of the relative-square ergodic theorem, the
coefficient vanishing holds for every bounded fibre test. -/

noncomputable section
namespace Dynamics.Joint.Strip
open MeasureTheory Filter Topology Finset
open scoped ComplexConjugate

theorem cesaro_cs (u : ℕ → ℝ) (N : ℕ) :
    Cesaro u N ^ 2 ≤ Cesaro (fun n => (u n)^2) N := by
  rcases eq_or_ne N 0 with rfl|h
  · simp [Cesaro]
  have b : 0 < (N:ℝ) := by positivity
  have ck := sq_sum_le_card_mul_sum_sq (s := range N) (f := u)
  rw [card_range] at ck
  unfold Cesaro
  rw [div_pow, pow_two (N:ℝ), ← div_div, div_le_div_iff_of_pos_right b,
    div_le_iff₀ b, mul_comm]
  exact ck

theorem cesaro_of_sq {u : ℕ → ℝ} (h : Tendsto (Cesaro (fun n => (u n)^2)) atTop (𝓝 0)) :
    Tendsto (Cesaro u) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  filter_upwards [h.eventually (gt_mem_nhds (pow_pos hε 2))] with N hN
  rw [dist_zero_right,Real.norm_eq_abs]
  apply lt_of_pow_lt_pow_left₀ 2 hε.le
  rw [sq_abs]
  exact lt_of_le_of_lt (cesaro_cs u N) hN

variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} [IsProbabilityMeasure μ]

def cross (g : Y → ℂ) (p : Y × Y) := g p.1 * conj (g p.2)

def square (F : ℕ → Y → ℂ) (n : ℕ) (p : Y × Y) :=
  (∑ k ∈ range n, cross (F k) p) / n

theorem square_limit {F : ℕ → Y → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (meas : ∀ n, Measurable (F n)) (bd : ∀ n y, ‖F n y‖ ≤ M)
    (point : ∀ᵐ p ∂μ.prod μ, Tendsto (fun n => square F n p) atTop (𝓝 0)) :
    Tendsto (Cesaro (fun n => ‖∫ y, F n y ∂μ‖)) atTop (𝓝 0) := by
  have b k p : ‖cross (F k) p‖ ≤ M*M := by
    rw [cross,norm_mul,RCLike.norm_conj]
    exact mul_le_mul (bd _ _) (bd _ _) (norm_nonneg _) hM
  have hint k : Integrable (cross (F k)) (μ.prod μ) := by
    have hm : Measurable (cross (F k)) := ((meas k).comp measurable_fst).mul
      (Complex.continuous_conj.measurable.comp ((meas k).comp measurable_snd))
    exact (integrable_const (M*M)).mono' hm.aestronglyMeasurable (Eventually.of_forall (b k))
  have bound (n : ℕ) : ∀ᵐ p ∂μ.prod μ, ‖square F n p‖ ≤ M*M := by
    filter_upwards with p
    rcases eq_or_ne n 0 with rfl|h
    · simp [square,mul_self_nonneg]
    rw [square,norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity),mul_comm (M*M)]
    refine (norm_sum_le _ _).trans ?_
    simpa using sum_le_sum (s := range n) (fun k _ => b k p)
  have hm n : AEStronglyMeasurable (square F n) (μ.prod μ) :=
    ((integrable_finset_sum (range n) (fun k _ => hint k)).div_const (n:ℂ)).aestronglyMeasurable
  have hl := tendsto_integral_of_dominated_convergence (F := square F) (f := fun _ => (0:ℂ))
    (fun _ => M*M) hm (integrable_const (M*M)) bound point
  simp only [integral_zero] at hl
  have ident (k : ℕ) : (∫ p, cross (F k) p ∂μ.prod μ) = (↑(‖∫ y, F k y ∂μ‖ ^ 2) : ℂ) := by
    refine (integral_prod_mul (μ := μ) (ν := μ) (F k) (fun y => conj (F k y))).trans ?_
    rw [integral_conj,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  have eq n : (∫ p, square F n p ∂μ.prod μ) =
      (Cesaro (fun k => ‖∫ y, F k y ∂μ‖ ^ 2) n : ℂ) := by
    unfold square Cesaro
    rw [integral_div,integral_finset_sum _ (fun k _ => hint k)]
    simp only [ident,Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_natCast]
  apply cesaro_of_sq
  have hr := (Complex.continuous_re.tendsto (0:ℂ)).comp hl
  simpa only [Function.comp_def,eq,Complex.ofReal_re,Complex.zero_re] using hr

/-- The absolute coefficient in Lemma 8.3, derived from the unweighted
relative-square limit that holds before the test function is selected. -/
theorem coefficient_decay {F : ℕ → Y → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (meas : ∀ n, Measurable (F n)) (bd : ∀ n y, ‖F n y‖ ≤ M)
    (point : ∀ᵐ p ∂μ.prod μ, Tendsto (fun n => square F n p) atTop (𝓝 0))
    (a : Y → ℂ) (ha : Measurable a) (ba : ∀ y, ‖a y‖ ≤ 1) :
    Tendsto (Cesaro (fun n => ‖∫ y, F n y * a y ∂μ‖)) atTop (𝓝 0) := by
  apply square_limit hM (fun n => (meas n).mul ha)
  · intro n y
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (ba y)).trans (bd n y))
  filter_upwards [point] with p hp
  have eq n : square (fun n y => F n y * a y) n p = square F n p * cross a p := by
    simp only [square,cross,map_mul]
    rw [div_mul_eq_mul_div,sum_mul]
    congr 1
    exact sum_congr rfl (fun i _ => by ring)
  simp_rw [eq]
  simpa using hp.mul_const (cross a p)

end Dynamics.Joint.Strip
