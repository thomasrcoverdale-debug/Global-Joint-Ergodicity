import Mixed.Defs

/-! Fixed-width sliding windows and the entropy-rate limit. -/
open MeasureTheory MeasurableSpace Filter Topology Finset
open scoped Classical
noncomputable section
namespace Mixed
set_option maxHeartbeats 900000
variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

private lemma scalar_slide (u : ℕ → ℝ) (hu : ∀ n, |u n| ≤ 1) (m N : ℕ) :
    (m:ℝ) * |(∑ n ∈ range N, u n) / (N:ℝ)| ≤
    ((∑ n ∈ range N, |∑ j : Fin m, u (n+j.val)|) + m * (2*(m:ℝ))) / (N:ℝ) := by
  have shift (j : Fin m) :
      ∑ n ∈ range N, u n = (∑ n ∈ range N, u (n+j.val)) +
      ((∑ i ∈ range j.val, u i) - ∑ i ∈ range j.val, u (N+i)) := by
    have h := sum_range_add u N j.val
    rw [Nat.add_comm N, sum_range_add] at h
    have he : (∑ n ∈ range N, u (j.val+n)) = (∑ n ∈ range N, u (n+j.val)) :=
      sum_congr rfl fun n _ => congrArg u (Nat.add_comm _ _)
    linarith
  have bound (j : Fin m) (r : ℕ) : |∑ i ∈ range j.val, u (r+i)| ≤ (m:ℝ) := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => hu (r+i)).trans ?_)
    simp
  let E (j : Fin m) := (∑ i ∈ range j.val, u i) - ∑ i ∈ range j.val, u (N+i)
  have e (j : Fin m) : |E j| ≤ 2 * (m:ℝ) := by
    have b := bound j 0
    simp only [zero_add] at b
    exact (abs_sub _ _).trans (by linarith [bound j N])
  have eq := congrArg (fun F : Fin m → ℝ => ∑ j, F j) (funext shift)
  dsimp only at eq
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_add_distrib,
      sum_comm (s := univ) (t := range N)] at eq
  have rev (a : ℝ) : (m:ℝ) * |a| = |(m:ℝ) * a| := by
    simp [abs_mul]
  rw [abs_div, show |(N:ℝ)| = N by simp, ← mul_div_assoc, rev, eq]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine (abs_add_le _ _).trans (add_le_add (abs_sum_le_sum_abs _ _) ?_)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa using (sum_le_sum (s := univ) fun j _ => e j)

def avgError (μ : Measure X) (z : ℕ → X → ℝ) (N : ℕ) :=
  ∫ x, |(∑ n ∈ range N, z n x) / (N:ℝ)| ∂μ

def window (μ : Measure X) (z : ℕ → X → ℝ) (m n : ℕ) :=
  ∫ x, |∑ j : Fin m, z (n+j.val) x| ∂μ

theorem slide (z : ℕ → X → ℝ) (iz : ∀ n, Integrable (z n) μ)
    (bz : ∀ n x, |z n x| ≤ 1) (m N : ℕ) :
    m * avgError μ z N ≤ ((∑ n ∈ range N, window μ z m n) + m * (2*(m:ℝ))) / (N:ℝ) := by
  have i1 : Integrable (fun x => ∑ n ∈ range N, z n x) μ :=
    integrable_finset_sum _ fun n _ => iz n
  have i2 (n : ℕ) : Integrable (fun x => |∑ j : Fin m, z (n+j.val) x|) μ :=
    (integrable_finset_sum _ fun j _ => iz (n+j.val)).abs
  have i3 := integrable_finset_sum (range N) fun n _ => i2 n
  have h := integral_mono (((i1.div_const (N:ℝ)).abs).const_mul (m:ℝ))
    ((i3.add (integrable_const (m * (2*(m:ℝ))))).div_const (N:ℝ))
    (fun x => scalar_slide (fun n => z n x) (fun n => bz n x) m N)
  simp only [Pi.add_apply,integral_const_mul,integral_div,integral_add i3 (integrable_const _),
    integral_finset_sum _ (fun n _ => i2 n),integral_const,measureReal_univ_eq_one,one_smul] at h
  exact h

end Mixed
