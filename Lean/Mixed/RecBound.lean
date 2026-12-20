import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! The product of two conditional means of an indicator has integral on its
set at least the cube of the measure. We use a bounded reciprocal cut off at
one third of that measure. This does not require any relation between the
two conditioning fields. -/
open MeasureTheory Filter
open scoped Classical
noncomputable section
namespace Mixed
namespace Recurrence

private def cost (a p : ℝ) := a ^ 3 / max p (a / 3)

private lemma cost_nonneg {a : ℝ} (ha : 0 < a) (p : ℝ) : 0 ≤ cost a p := by
  unfold cost
  exact div_nonneg (by positivity) (le_max_of_le_right (by positivity))

private lemma cost_le {a : ℝ} (ha : 0 < a) (p : ℝ) : cost a p ≤ 3 * a ^ 2 := by
  calc cost a p
    _ ≤ a ^ 3 / (a / 3) := div_le_div_of_nonneg_left (by positivity)
      (by positivity) (le_max_right _ _)
    _ = _ := by field_simp; ring

private lemma cost_mul_le {a : ℝ} (ha : 0 < a) (p : ℝ) : cost a p * p ≤ a ^ 3 := by
  have hp : 0 < max p (a/3) := lt_max_of_lt_right (by positivity)
  calc
    _ ≤ cost a p * max p (a/3) :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) (cost_nonneg ha _)
    _ = _ := div_mul_cancel₀ _ hp.ne'

private lemma cost_eq {a p : ℝ} (ha : 0 < a) (hp : p ≤ a/3) :
    cost a p = 3 * a ^ 2 := by
  rw [cost, max_eq_right hp]
  field_simp
  ring

private lemma cost_necessary {a p q : ℝ} (ha : 0 < a) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    3 * a ^ 2 ≤ p * q + cost a p + cost a q := by
  rcases le_or_gt p (a/3) with sp | sp
  · rw [cost_eq ha sp]
    linarith [mul_nonneg hp hq, cost_nonneg ha q]
  rcases le_or_gt q (a/3) with sq | sq
  · rw [cost_eq ha sq]
    linarith [mul_nonneg hp hq, cost_nonneg ha p]
  have pq : 0 ≤ p * q := mul_nonneg hp hq
  have cp := cost_nonneg ha p
  have cq := cost_nonneg ha q
  have eq : p * q * cost a p * cost a q = (a^2)^3 := by
    rw [cost, cost, max_eq_left sp.le, max_eq_left sq.le]
    have hp' : 0 < p := by linarith
    have hq' : 0 < q := by linarith
    field_simp
    ring
  have key := Real.geom_mean_le_arith_mean3_weighted (by norm_num) (by norm_num)
    (by norm_num) pq cp cq (add_thirds 1)
  rw [← Real.mul_rpow pq cp, ← Real.mul_rpow (mul_nonneg pq cp) cq, eq,
    ← Real.rpow_natCast _ 3, ← Real.rpow_mul (sq_nonneg a),
    show ((3 : ℕ) * ((1 : ℝ) / 3)) = 1 by norm_num, Real.rpow_one] at key
  linarith

variable {X : Type*} {m m' : MeasurableSpace X} [mX : MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {A : Set X}

omit [IsProbabilityMeasure μ] in
private lemma cost_integrable [IsFiniteMeasure μ] {a : ℝ} (ha : 0 < a) {p : X → ℝ}
    (hp : StronglyMeasurable p) : Integrable (fun x => cost a (p x)) μ := by
  have cont : Continuous (cost a) := continuous_const.div
    (continuous_id.max continuous_const) (fun x => ne_of_gt
      (show 0 < max x (a/3) from lt_max_of_lt_right (by positivity)))
  refine (integrable_const (3*a^2)).mono'
    (cont.comp_stronglyMeasurable hp).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (cost_nonneg ha _)]
  exact cost_le ha _

private lemma cost_integral_le (hA : MeasurableSet A) (hm : m ≤ mX) {a : ℝ} (ha : 0 < a) :
    (∫ x in A, cost a (μ[A.indicator (fun _ => (1:ℝ))|m] x) ∂μ) ≤ a^3 := by
  let f := A.indicator (fun _ => (1:ℝ))
  let p := μ[f|m]
  let c := fun x => cost a (p x)
  have cont : Continuous (cost a) := continuous_const.div
    (continuous_id.max continuous_const) (fun x => ne_of_gt
      (show 0 < max x (a/3) from lt_max_of_lt_right (by positivity)))
  have mc : StronglyMeasurable[m] c := cont.comp_stronglyMeasurable stronglyMeasurable_condExp
  have ic : Integrable c μ := cost_integrable ha (stronglyMeasurable_condExp.mono hm)
  have eq : c * f = A.indicator c := by
    funext x
    by_cases hx : x ∈ A <;> simp [hx,f]
  have pull : μ[c*f|m] =ᵐ[μ] c * p := condExp_mul_of_stronglyMeasurable_left
    mc (by rw [eq]; exact ic.indicator hA) ((integrable_const _).indicator hA)
  have i : Integrable (c*p) μ := integrable_condExp.congr pull
  change (∫ x in A, c x ∂μ) ≤ a^3
  rw [← integral_indicator hA, ← eq, ← integral_condExp hm (f := c*f), integral_congr_ae pull]
  calc
    _ ≤ ∫ _x : X, a^3 ∂μ := integral_mono i (integrable_const _) (fun _ => cost_mul_le ha _)
    _ = _ := by simp

private lemma proj_bounds (hA : MeasurableSet A) (hm : m ≤ mX) :
    ∀ᵐ x ∂μ, μ[A.indicator (fun _ => (1:ℝ))|m] x ∈ Set.Icc (0:ℝ) 1 := by
  let f := A.indicator (fun _ => (1:ℝ))
  have lo : 0 ≤ᵐ[μ] μ[f|m] := condExp_nonneg
    (ae_of_all _ fun x => by by_cases hx : x ∈ A <;> simp [f,hx])
  have hi : μ[f|m] ≤ᵐ[μ] μ[fun _ => (1:ℝ)|m] := condExp_mono
    ((integrable_const _).indicator hA) (integrable_const _)
    (ae_of_all _ fun x => by by_cases hx : x ∈ A <;> simp [f,hx])
  rw [condExp_const hm] at hi
  filter_upwards [lo,hi] with x h₁ h₂
  exact ⟨h₁,h₂⟩

lemma proj_integrable (hA : MeasurableSet A) (hm : m ≤ mX) (hm' : m' ≤ mX) :
    Integrable (fun x => μ[A.indicator (fun _ => (1:ℝ))|m] x *
      μ[A.indicator (fun _ => (1:ℝ))|m'] x) μ := by
  let f := A.indicator (fun _ => (1:ℝ))
  have p : Integrable (μ[f|m]) μ := integrable_condExp
  have q : Integrable (μ[f|m']) μ := integrable_condExp
  refine (integrable_const (1:ℝ)).mono'
    (p.aestronglyMeasurable.mul q.aestronglyMeasurable) ?_
  filter_upwards [proj_bounds hA hm (μ := μ),proj_bounds hA hm' (μ := μ)] with x hx hy
  simp only [Pi.mul_apply, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hx.1 hy.1)]
  exact mul_le_one₀ hx.2 hy.1 hy.2

theorem cond_product_lower (hA : MeasurableSet A) (hm : m ≤ mX) (hm' : m' ≤ mX) :
    μ.real A ^ 3 ≤ ∫ x in A, μ[A.indicator (fun _ => (1:ℝ))|m] x *
      μ[A.indicator (fun _ => (1:ℝ))|m'] x ∂μ := by
  let a := μ.real A
  let f := A.indicator (fun _ => (1:ℝ))
  let p := μ[f|m]
  let q := μ[f|m']
  have lo : ∀ᵐ x ∂μ.restrict A, 0 ≤ p x ∧ 0 ≤ q x := by
    apply ae_restrict_of_ae
    filter_upwards [proj_bounds hA hm (μ := μ),proj_bounds hA hm' (μ := μ)] with x hx hy
    exact ⟨hx.1,hy.1⟩
  rcases (show 0 ≤ a from measureReal_nonneg).eq_or_lt with hz | ha
  · change a^3 ≤ _
    rw [← hz,zero_pow (by decide : 3 ≠ 0)]
    apply integral_nonneg_of_ae
    filter_upwards [lo] with x hx
    exact mul_nonneg hx.1 hx.2
  have ip : Integrable (fun x => cost a (p x)) (μ.restrict A) :=
    cost_integrable ha (stronglyMeasurable_condExp.mono hm)
  have iq : Integrable (fun x => cost a (q x)) (μ.restrict A) :=
    cost_integrable ha (stronglyMeasurable_condExp.mono hm')
  have ipq : Integrable (fun x => p x * q x) (μ.restrict A) :=
    (proj_integrable (μ := μ) hA hm hm').integrableOn
  have lower : (∫ _x in A, 3 * a^2 ∂μ) ≤
      ∫ x in A, p x * q x + cost a (p x) + cost a (q x) ∂μ := by
    apply integral_mono_ae (integrable_const _) ((ipq.add ip).add iq)
    filter_upwards [lo] with x hx
    exact cost_necessary ha hx.1 hx.2
  have it : Integrable (fun x => p x * q x + cost a (p x)) (μ.restrict A) := ipq.add ip
  rw [setIntegral_const, smul_eq_mul, integral_add it iq, integral_add ipq ip] at lower
  have cp : (∫ x in A, cost a (p x) ∂μ) ≤ a^3 := cost_integral_le hA hm ha
  have cq : (∫ x in A, cost a (q x) ∂μ) ≤ a^3 := cost_integral_le hA hm' ha
  change a^3 ≤ ∫ x in A, p x * q x ∂μ
  change a * (3 * a^2) ≤ _ at lower
  linarith

end Recurrence
end Mixed
