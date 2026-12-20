import Dynamics.SevenFinal

/-! # Absolute correlation errors
Manuscript (16). The phase is chosen separately at each lattice point.
This also works for countably supported laws and different projections. -/
open Filter MeasureTheory Topology Finset
open scoped Classical ComplexConjugate InnerProductSpace
noncomputable section
namespace Dynamics.JointRotation.Recurrence
open Diagonal Convergence Offset
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1800

variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ}
    {f g : ι → X → ℂ} {f₀ : X → ℂ} {w : Times ι → ℂ} {q : Times ι → ℝ}

def corr (μ : Measure X) (U : ι → Equiv.Perm X) (f₀ : X → ℂ) (f : ι → X → ℂ)
    (m : Times ι) := ∫ x, f₀ x * tensor U f m x ∂μ

def weighted (q : Times ι → ℝ) (w : Times ι → ℂ) (m : Times ι) := (q m : ℂ) * w m

omit [MeasurableSpace X] [Fintype ι] in
theorem weighted_dom (hq : Law q) (hw : ∀ m, ‖w m‖ ≤ 1) :
    Dom q 1 (weighted q w) := by
  refine ⟨hq,zero_le_one,fun m => ?_⟩
  simp only [weighted,norm_mul,Complex.norm_real,Real.norm_of_nonneg (hq.1 m),one_mul]
  exact mul_le_of_le_one_right (hq.1 m) (hw m)

theorem paired (hq : Law q) (hu : ∀ i, Pres μ (U i)) (h₀ : BM f₀) (hf : ∀ i, BM (f i))
    (hw : ∀ m, ‖w m‖ ≤ 1) :
    Summable (fun m => weighted q w m * corr μ U f₀ f m) ∧
    (∑' m, weighted q w m * corr μ U f₀ f m) =
      ⟪element μ (fun x => conj (f₀ x)),avg μ U f (weighted q w)⟫_ℂ := by
  obtain ⟨h₀,c,hc,b₀⟩ := h₀
  choose B hb hB using fun i => (hf i).2
  let F := fun m x => w m * (f₀ x * tensor U f m x)
  have hm (m : Times ι) : Measurable (F m) := measurable_const.mul
    (h₀.mul (univ.measurable_prod fun i _ => (hf i).1.comp (hu i (m i)).measurable))
  have bound (m : Times ι) (x : X) : ‖F m x‖ ≤ 1 * (c * ∏ i, B i) := by
    simp only [F,tensor,norm_mul,norm_prod]
    exact mul_le_mul (hw m) (mul_le_mul (b₀ x) (prod_le_prod
      (fun _ _ => norm_nonneg _) (fun i _ => hB i _)) (by positivity) hc)
      (by positivity) zero_le_one
  have he (m) : weighted q w m * corr μ U f₀ f m = (q m : ℂ) * ∫ x, F m x ∂μ := by
    simp only [corr,weighted,F,integral_const_mul,mul_assoc]
  simp_rw [he]
  constructor
  · refine Summable.of_norm_bounded _ ((hq.2.mul_right (1 * (c * ∏ i, B i))).summable) ?_
    intro m
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hq.1 m)]
    apply mul_le_mul_of_nonneg_left _ (hq.1 m)
    have b := norm_integral_le_of_norm_le_const (μ := μ) (ae_of_all μ (bound m))
    simpa using b
  · have hh : BM (fun x => conj (f₀ x)) :=
      ⟨Complex.continuous_conj.measurable.comp h₀,c,hc,fun x => by simpa using b₀ x⟩
    change expect q (fun m => ∫ x, F m x ∂μ) = _
    rw [exchange hq F hm bound,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [element_ae (μ := μ) hh,(weighted_dom hq hw).rep hu hf] with x hx hy
    simp only [RCLike.inner_apply,hx,hy,starRingEnd_self_apply,raw,← tsum_mul_right,expect]
    apply tsum_congr
    intro m
    simp only [F,weighted]
    ring

theorem absolute_error (hl : ∀ n, Law (ρ n)) (hu : ∀ i, Pres μ (U i))
    (h₀ : BM f₀) (hf : ∀ i, BM (f i)) (hg : ∀ i, BM (g i))
    (h : ∀ l : ℕ → Times ι → ℂ, (∀ n, Dom (ρ n) 1 (l n)) →
      Tendsto (fun n => dist (avg μ U f (l n)) (avg μ U g (l n))) atTop (𝓝 0)) :
    Tendsto (fun n => ∑' m, ρ n m * ‖corr μ U f₀ f m - corr μ U f₀ g m‖) atTop (𝓝 0) := by
  let Δ := fun m => corr μ U f₀ f m - corr μ U f₀ g m
  let a := fun m => (‖Δ m‖ : ℂ) / Δ m
  have ha (m) : ‖a m‖ ≤ 1 := by
    rw [show a m = _ from rfl,norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
    exact div_le_one_of_le₀ le_rfl (norm_nonneg _)
  have cancel (m) : a m * Δ m = (‖Δ m‖ : ℂ) := by
    by_cases hz : Δ m = 0
    · simp [hz]
    exact div_mul_cancel₀ _ hz
  let v := element μ (fun x => conj (f₀ x))
  let l := fun n => weighted (ρ n) a
  have lim := (h l (fun n => weighted_dom (hl n) ha)).const_mul ‖v‖
  rw [mul_zero] at lim
  refine squeeze_zero (fun n => tsum_nonneg (fun m => mul_nonneg ((hl n).1 m) (norm_nonneg _)))
    (fun n => ?_) lim
  have h1 := paired (hl n) hu h₀ hf ha
  have h2 := paired (hl n) hu h₀ hg ha
  have eq : ((∑' m, ρ n m * ‖Δ m‖ : ℝ) : ℂ) = ⟪v,avg μ U f (l n) - avg μ U g (l n)⟫_ℂ := by
    rw [Complex.ofReal_tsum,inner_sub_right,← h1.2,← h2.2,← h1.1.tsum_sub h2.1]
    apply tsum_congr
    intro m
    rw [Complex.ofReal_mul,← cancel,← mul_assoc]
    simp only [Δ,weighted,mul_sub]
  rw [dist_eq_norm]
  refine le_trans ?_ (norm_inner_le_norm (𝕜 := ℂ) v (avg μ U f (l n) - avg μ U g (l n)))
  rw [← eq,Complex.norm_real,Real.norm_eq_abs]
  exact le_abs_self _

end Dynamics.JointRotation.Recurrence
