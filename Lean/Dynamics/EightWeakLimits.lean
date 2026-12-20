import Dynamics.EightWeakTests

/-! # The two endpoint limits for three-dot correlations

A complete gap contributes nothing after the preceding spike.
This gives the sharp endpoint limits without counting preceding spikes. -/
open MeasureTheory Filter Topology Finset
open scoped Classical
noncomputable section
namespace Dynamics.ThreeDot
set_option maxHeartbeats 800000

variable {f : ℕ → ℂ} (hf : ∀ k, f k = if (∃ j : ℕ, k=2^j) then 1 else 0)

include hf in
theorem end_gap (j k : ℕ) (lo : 2^j + 1 ≤ k) (hi : k ≤ 2^(j+1)) :
    logSum f (2^k-1) = logSum f (2^(2^j+1)-1) := by
  induction k,lo using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    have miss : ¬ ∃ i : ℕ, k = 2^i := by
      rintro ⟨i,rfl⟩
      rcases le_or_gt i j with l|r
      · have := Nat.pow_le_pow_right (by decide : 0 < 2) l
        omega
      · have := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_of_lt r)
        omega
    rw [block_sum,hf,if_neg miss,smul_zero,add_zero,ih (by omega)]

include hf in
theorem end_gap_bound (j : ℕ) :
    ‖prefixAvg f (2^(2^(j+1)))‖ ≤ 2 / (2:ℝ)^(2^j) := by
  let t := (2:ℕ)^j
  have pt : 0 < t := pow_pos (by decide) _
  have b (n : ℕ) : ‖f n‖ ≤ 1 := by rw [hf]; split <;> simp
  have s (n : ℕ) : ‖logSum f n‖ ≤ (n:ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    simpa using (sum_le_sum (s := range n) fun i _ => b (Nat.log 2 (i+1)))
  have z : ‖logSum f (2^(2^(j+1))-1)‖ ≤ (2:ℝ)^(t+1) := by
    have lo : t + 1 ≤ 2^(j+1) := by rw [pow_succ]; change t+1 ≤ t*2; omega
    rw [end_gap hf j _ lo le_rfl]
    refine (s _).trans ?_
    exact_mod_cast (Nat.sub_le ((2:ℕ)^(t+1)) 1)
  rw [prefixAvg,norm_smul,Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left z (by positivity)).trans (le_of_eq ?_)
  push_cast
  rw [show (2:ℕ)^(j+1) = t+t by rw [pow_succ,Nat.mul_two],pow_add,pow_succ]
  change ((2:ℝ)^t * 2^t)⁻¹ * (2^t*2) = 2 / 2^t
  field_simp
  ring

theorem tendsto_exp : Tendsto (fun j : ℕ => (2:ℕ)^j) atTop atTop :=
  Nat.tendsto_pow_atTop_atTop_of_one_lt one_lt_two

include hf in
theorem before_spike : Tendsto (fun j : ℕ => prefixAvg f (2^(2^j))) atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact squeeze_zero (fun _ => norm_nonneg _) (end_gap_bound hf)
    (tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1:ℝ)<2)).comp tendsto_exp))

include hf in
theorem after_spike : Tendsto (fun j : ℕ => prefixAvg f (2^(2^j+1))) atTop (𝓝 (1/2:ℂ)) := by
  have lim := ((before_spike hf).add (tendsto_const_nhds (x := (1:ℂ)))).const_smul ((2:ℝ)⁻¹)
  rw [zero_add,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_ofNat,
    mul_one] at lim
  rw [one_div]
  apply lim.congr'
  filter_upwards with j
  have eq := sub_eq_iff_eq_add.mp (recover f (2^j))
  rw [hf,if_pos ⟨j,rfl⟩,add_comm (1:ℂ)] at eq
  rw [← eq,inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]

theorem at_endpoint {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) {x : ℂ}
    (lim : Tendsto (fun j => prefixAvg f (n j)) atTop (𝓝 x)) :
    Tendsto (fun j => logAvg f (n j - 1)) atTop (𝓝 x) := by
  have hc : Tendsto (fun j => 1 - (n j : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hn).inv_tendsto_atTop
  have hh := (hc.inv₀ one_ne_zero).smul lim
  rw [inv_one,one_smul] at hh
  apply hh.congr'
  filter_upwards [hn.eventually (eventually_ge_atTop 2)] with j hj
  have h₁ : (n j:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h₂ : (n j:ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show n j ≠ 1 by omega))
  rw [prefixAvg,smul_smul]
  have e : (1-(n j:ℝ)⁻¹)⁻¹ * (n j:ℝ)⁻¹ = ((n j-1:ℕ):ℝ)⁻¹ := by
    rw [Nat.cast_sub (by omega : 1 ≤ n j),Nat.cast_one]
    field_simp
    ring
  rw [e,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast]
  rfl

include hf in
theorem sharp_limits :
    Tendsto (fun j : ℕ => logAvg f (2^(2^j+1)-1)) atTop (𝓝 (1/2:ℂ)) ∧
    Tendsto (fun j : ℕ => logAvg f (2^(2^(j+1))-1)) atTop (𝓝 0) :=
  ⟨at_endpoint (tendsto_exp.comp ((tendsto_add_atTop_nat 1).comp tendsto_exp)) (after_spike hf),
   at_endpoint (tendsto_exp.comp (tendsto_exp.comp (tendsto_add_atTop_nat 1)))
     ((before_spike hf).comp (tendsto_add_atTop_nat 1))⟩

end Dynamics.ThreeDot
