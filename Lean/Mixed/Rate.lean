import Mixed.Sliding

/-! Pass from the fixed block bound to the vanishing of the mean absolute error.
Choose the tilt, then the block length, then the length of the average. -/
open MeasureTheory MeasurableSpace Filter Topology Finset
open scoped Classical
noncomputable section
namespace Mixed
set_option maxHeartbeats 900000
variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

theorem rate (z : ℕ → X → ℝ) (iz : ∀ n, Integrable (z n) μ)
    (bz : ∀ n x, |z n x| ≤ 1) (H : ℕ → ℝ)
    (hH : Tendsto (fun m => H m / (m:ℝ)) atTop (𝓝 0))
    (hb : ∀ (t : ℝ), 0 < t → t ≤ 1/2 → ∀ m : ℕ, ∃ R : ℕ → ℝ,
        Tendsto (fun N : ℕ => (∑ n ∈ range N, R n) / (N:ℝ)) atTop (𝓝 2) ∧
        ∀ n, t * window μ z m n ≤ H m + 2*t^2*m + R n) :
    Tendsto (avgError μ z) atTop (𝓝 0) := by
  rw [tendsto_order]
  refine ⟨fun a ha => Eventually.of_forall fun N =>
    lt_of_lt_of_le ha (integral_nonneg fun _ => abs_nonneg _), ?_⟩
  intro ε he
  let t := min (ε / 4) (1 / 2)
  have ht : 0 < t := by unfold t; positivity
  have hte : t ≤ ε / 4 := min_le_left _ _
  have gap : 0 < t * ε - 2 * t^2 := by nlinarith
  have vanish (a : ℝ) : Tendsto (fun n : ℕ => a / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have blim := hH.add (vanish 2)
  rw [add_zero] at blim
  obtain ⟨m, hm, hm'⟩ := ((eventually_gt_atTop (0:ℕ)).and (blim.eventually_lt_const gap)).exists
  have mp : 0 < (m:ℝ) := by exact_mod_cast hm
  rw [← add_div, div_lt_iff₀ mp] at hm'
  have good : H m + 2*t^2*m + 2 + 0 < t * (m * ε) := by linarith
  obtain ⟨R,hR, h⟩ := hb t ht (min_le_right _ _) m
  have hlim := ((tendsto_const_nhds (x := H m + 2*t^2*m)).add hR).add
    (vanish (t * (m * (2*(m:ℝ)))))
  filter_upwards [hlim.eventually_lt_const good, eventually_gt_atTop (0:ℕ)] with N hN np
  have np' : 0 < (N:ℝ) := by exact_mod_cast np
  refine lt_of_mul_lt_mul_left ?_ mp.le
  refine lt_of_mul_lt_mul_left ?_ ht.le
  refine lt_of_le_of_lt ((mul_le_mul_of_nonneg_left (slide z iz bz m N) ht.le).trans ?_) hN
  rw [← mul_div_assoc, mul_add, add_div, Finset.mul_sum]
  apply add_le_add_right
  have sum := sum_le_sum (s := range N) fun i _ => h i
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at sum
  have aux := div_le_div_of_nonneg_right sum np'.le
  rwa [add_div, mul_div_cancel_left₀ _ np'.ne'] at aux

end Mixed
