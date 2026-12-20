import Mixed.Defs

/-! # Entropy cost of a binary word

The two signs of a product likelihood control the absolute value of the
correlation. Taking logarithms incurs the information cost of the selected
word, whose expectation is precisely its entropy. -/
open MeasureTheory Finset
open scoped Classical
noncomputable section

namespace Mixed

set_option maxHeartbeats 750000

private lemma gibbs_log {t u : ℝ} (ht : t ≤ 1 / 2) (hu : |u| ≤ t) :
    u ≤ Real.log (1 + u) + 2 * t ^ 2 := by
  have hu' := (abs_le.mp hu).1
  have pos : 0 < 1 + u := by linarith
  have inv : (1 + u)⁻¹ ≤ 1 - u + 2 * u ^ 2 := by
    rw [inv_le_iff_one_le_mul₀ pos]
    nlinarith [mul_nonneg (sq_nonneg u) (show 0 ≤ 1 + 2*u by linarith)]
  have sq : u ^ 2 ≤ t ^ 2 := sq_le_sq.mpr (hu.trans (le_abs_self _))
  linarith [Real.one_sub_inv_le_log_of_pos pos]

private lemma gibbs_one_sign {m : ℕ} {q t : ℝ} (ht : t ≤ 1/2) (hq : 0 < q)
    (u : Fin m → ℝ) (hu : ∀ i, |u i| ≤ t) :
    ∑ i, u i ≤ -Real.log q + 2 * t ^ 2 * m + q * ∏ i, (1 + u i) := by
  have hp (i) : 0 < 1 + u i := by linarith [(abs_le.mp (hu i)).1]
  have hlog := Real.log_le_self
    (mul_pos hq (prod_pos (s := univ) fun i _ => hp i)).le
  rw [Real.log_mul hq.ne' (prod_pos fun i _ => hp i).ne',
    Real.log_prod _ _ (fun i _ => (hp i).ne')] at hlog
  have hsum := sum_le_sum (s := univ) fun i _ => gibbs_log ht (hu i)
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  linarith

private lemma gibbs_two_signs {m : ℕ} {q t : ℝ} (ht : t ≤ 1/2) (hq : 0 < q)
    (u : Fin m → ℝ) (hu : ∀ i, |u i| ≤ t) :
    |∑ i, u i| ≤ -Real.log q + 2 * t ^ 2 * m +
      q * ((∏ i, (1 + u i)) + ∏ i, (1 + -u i)) := by
  have hp (i) : 0 < 1 + u i := by linarith [(abs_le.mp (hu i)).1]
  have hn (i) : 0 < 1 + -u i := by linarith [(abs_le.mp (hu i)).2]
  rw [abs_le']
  constructor
  · refine (gibbs_one_sign ht hq u hu).trans (add_le_add_left ?_ _)
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (prod_nonneg fun i _ => (hn i).le)) hq.le
  · rw [← sum_neg_distrib]
    refine (gibbs_one_sign ht hq (fun i => -u i)
      (fun i => by rw [abs_neg]; exact hu i)).trans (add_le_add_left ?_ _)
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
      (prod_nonneg fun i _ => (hp i).le)) hq.le

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {m : ℕ}

private lemma gibbs_bit_bound (a : Bool) {v : ℝ} (hv : |v| ≤ 1)
    {t : ℝ} (ht : 0 < t) : |t * bit a * v| ≤ t := by
  cases a
  · simpa [bit] using ht.le
  · simpa [bit, abs_mul, abs_of_pos ht] using mul_le_mul_of_nonneg_left hv ht.le

private lemma gibbs_integrable (u : Fin m → X → ℝ)
    (hu : ∀ i, Measurable (u i)) (hb : ∀ i x, |u i x| ≤ 1/2) :
    Integrable (fun x => ∏ j, (1 + u j x)) μ := by
  refine (integrable_const (μ := μ) ((2:ℝ)^m)).mono' ?_ ?_
  · exact (univ.measurable_prod fun j _ =>
      measurable_const.add (hu j)).aestronglyMeasurable
  · apply ae_of_all
    intro x
    rw [Real.norm_eq_abs, abs_prod]
    calc
      _ ≤ ∏ _ : Fin m, (2:ℝ) := by
          refine prod_le_prod (fun j _ => abs_nonneg _) fun j _ => ?_
          exact (abs_add_le _ _).trans (by rw [abs_one]; linarith [hb j x])
      _ = _ := by simp

private lemma gibbs_mass_pos (μ : Measure X) [IsProbabilityMeasure μ]
    (w : X → Fin m → Bool) : ∀ᵐ x ∂μ, 0 < mass μ w (w x) := by
  have ha : ∀ᵐ x ∂μ, ∀ b, w x = b → 0 < mass μ w b := by
    rw [ae_all_iff]
    intro b
    by_cases h : 0 < mass μ w b
    · exact ae_of_all μ fun _ _ => h
    · have hzero : mass μ w b = 0 := le_antisymm (not_lt.mp h) measureReal_nonneg
      rw [ae_iff]
      exact measure_mono_null (fun x hx => by
        change w x = b
        exact Classical.byContradiction (fun hn => hx fun he => (hn he).elim))
        ((measureReal_eq_zero_iff (μ := μ) (s := {x | w x = b})).mp hzero)
  filter_upwards [ha] with x hx using hx _ rfl

/-- A fixed-block bound obtained by weighting the two product likelihoods
of each binary word by its actual probability. No independence of the
second input coordinates is assumed. -/
theorem gibbs (w : X → Fin m → Bool) (mw : Measurable w)
    (y : Fin m → X → ℝ) (my : ∀ j, Measurable (y j)) (byy : ∀ j x, |y j x| ≤ 1)
    (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1/2) :
    t * (∫ x, |∑ j, bit (w x j) * y j x| ∂μ) ≤ entropy μ w + 2 * t^2 * (m:ℝ) +
    ∑ b, mass μ w b * ((∫ x, ∏ j, (1 + (t * bit (b j)) * y j x) ∂μ) +
      (∫ x, ∏ j, (1 + (-t * bit (b j)) * y j x) ∂μ)) := by
  let info (b : Fin m → Bool) : X → ℝ :=
    {x | w x = b}.indicator (fun _ => -Real.log (mass μ w b))
  let L (a : ℝ) (b : Fin m → Bool) (x : X) :=
    ∏ j, (1 + (a * bit (b j)) * y j x)
  let cost (b : Fin m → Bool) (x : X) :=
    mass μ w b * (L t b x + L (-t) b x)
  have ms (b : Fin m → Bool) : MeasurableSet {x | w x = b} :=
    mw (measurableSet_singleton b)
  have ii (b) : Integrable (info b) μ :=
    (integrable_const _).indicator (ms b)
  have hi : (∫ x, ∑ b, info b x ∂μ) = entropy μ w := by
    rw [integral_finset_sum _ fun b _ => ii b]
    refine sum_congr rfl fun b _ => ?_
    unfold info
    rw [integral_indicator_const _ (ms b), smul_eq_mul]
    simp only [mass, neg_mul, mul_neg]
  have iL (a : ℝ) (ha : |a| = t) (b : Fin m → Bool) : Integrable (L a b) μ := by
    refine gibbs_integrable (fun j x => a * bit (b j) * y j x)
      (fun j => measurable_const.mul (my j)) ?_
    intro j x
    simpa only [abs_mul, ha, abs_of_pos ht] using
      (gibbs_bit_bound (b j) (byy j x) ht).trans ht'
  have ip (b) := iL t (abs_of_pos ht) b
  have im (b) := iL (-t) (by rw [abs_neg, abs_of_pos ht]) b
  have ic (b) : Integrable (cost b) μ :=
    ((ip b).add (im b)).const_mul _
  have hc : (∫ x, ∑ b, cost b x ∂μ) =
      ∑ b, mass μ w b * ((∫ x, L t b x ∂μ) + (∫ x, L (-t) b x ∂μ)) := by
    rw [integral_finset_sum _ fun b _ => ic b]
    refine sum_congr rfl fun b _ => ?_
    unfold cost
    rw [integral_const_mul, integral_add (ip b) (im b)]
  have info_sum (x : X) : ∑ b, info b x = -Real.log (mass μ w (w x)) := by
    rw [sum_eq_single (w x)]
    · simp [info]
    · intro b _ hb
      simp [info, Ne.symm hb]
    · simp
  have cb (x : X) (b : Fin m → Bool) : 0 ≤ cost b x := by
    refine mul_nonneg measureReal_nonneg (add_nonneg (prod_nonneg fun j _ => ?_)
      (prod_nonneg fun j _ => ?_))
    · linarith [(abs_le.mp (gibbs_bit_bound (b j) (byy j x) ht)).1]
    · simp only [neg_mul]
      linarith [(abs_le.mp (gibbs_bit_bound (b j) (byy j x) ht)).2]
  rw [← integral_const_mul, ← hi]
  change _ ≤ _ + _ + ∑ b, mass μ w b * ((∫ x, L t b x ∂μ) + (∫ x, L (-t) b x ∂μ))
  rw [← hc]
  have iI := integrable_finset_sum univ (fun b _ => ii b)
  have iC := integrable_finset_sum univ (fun b _ => ic b)
  have iT := integrable_const (μ := μ) (2 * t ^ 2 * (m:ℝ))
  have eq : (∫ x, (∑ b, info b x) + 2 * t ^ 2 * (m:ℝ) + ∑ b, cost b x ∂μ) =
      (∫ x, ∑ b, info b x ∂μ) + 2 * t ^ 2 * (m:ℝ) + (∫ x, ∑ b, cost b x ∂μ) := by
    have hsum : Integrable (fun x => (∑ b, info b x) + 2 * t ^ 2 * (m:ℝ)) μ := iI.add iT
    rw [integral_add hsum iC, integral_add iI iT, integral_const,
      measureReal_univ_eq_one, one_smul]
  rw [← eq]
  refine integral_mono_of_nonneg (ae_of_all μ fun x => mul_nonneg ht.le (abs_nonneg _))
    ((iI.add iT).add iC) ?_
  filter_upwards [gibbs_mass_pos μ w] with x hx
  change t * |∑ j, bit (w x j) * y j x| ≤
    (∑ b, info b x) + 2 * t ^ 2 * (m:ℝ) + ∑ b, cost b x
  rw [info_sum]
  refine le_trans ?_ (add_le_add_left
    (single_le_sum (f := fun b => cost b x) (fun b _ => cb x b) (mem_univ (w x))) _)
  have h := gibbs_two_signs ht' hx (fun j => t * bit (w x j) * y j x)
    (fun j => gibbs_bit_bound (w x j) (byy j x) ht)
  rw [← abs_of_pos ht, ← abs_mul, mul_sum]
  simpa only [cost, L, neg_mul, abs_of_pos ht, mul_assoc] using h

end Mixed
