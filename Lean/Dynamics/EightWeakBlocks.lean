import Dynamics.EightWeakMixing
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Extracting a complete dyadic block

At consecutive dyadic endpoints the normalized sums recover a single
iterate. This argument works for arbitrary normed spaces, so it also
detects failure of the strong product test. -/
open MeasureTheory Filter Topology Finset
noncomputable section
namespace Dynamics.ThreeDot
set_option maxHeartbeats 700000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def logSum (f : ℕ → E) (N : ℕ) : E :=
  ∑ r ∈ range N, f (Nat.log 2 (r+1))

def average (f : ℕ → E) (N : ℕ) := (N:ℝ)⁻¹ • logSum f N

def prefixAvg (f : ℕ → E) (N : ℕ) := (N:ℝ)⁻¹ • logSum f (N-1)

theorem block_sum (f : ℕ → E) (k : ℕ) :
    logSum f (2^(k+1)-1) = logSum f (2^k-1) + ((2:ℝ)^k) • f k := by
  have hp : 0 < (2:ℕ)^k := by positivity
  have he : (2:ℕ)^(k+1)-1 = (2^k-1) + 2^k := by rw [pow_succ]; omega
  rw [he,logSum,logSum,sum_range_add]
  congr 1
  calc
    _ = ∑ _i ∈ range (2^k), f k := by
      apply sum_congr rfl
      intro i hi
      rw [mem_range] at hi
      rw [Nat.log_eq_of_pow_le_of_lt_pow (m := k) (by omega) (by rw [pow_succ]; omega)]
    _ = _ := by rw [sum_const,card_range,← Nat.cast_smul_eq_nsmul ℝ]; norm_cast

theorem recover (f : ℕ → E) (k : ℕ) :
    (2:ℝ) • prefixAvg f (2^(k+1)) - prefixAvg f (2^k) = f k := by
  simp only [prefixAvg,block_sum,Nat.cast_pow,Nat.cast_ofNat,smul_smul]
  have he : (2:ℝ) * (2^(k+1))⁻¹ = (2^k)⁻¹ := by rw [pow_succ]; field_simp; ring
  rw [he,smul_add,inv_smul_smul₀ (by positivity : (2:ℝ)^k ≠ 0),add_sub_cancel_left]

theorem prefix_tendsto {f : ℕ → E} {x : E} (h : Tendsto (average f) atTop (𝓝 x)) :
    Tendsto (prefixAvg f) atTop (𝓝 x) := by
  have hc : Tendsto (fun n : ℕ => 1 - (n:ℝ)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub
      (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop
  have hh := hc.smul (h.comp (tendsto_sub_atTop_nat 1))
  rw [one_smul] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  have h₁ : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h₂ : (n:ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show n ≠ 1 by omega))
  change (1-(n:ℝ)⁻¹) • average f (n-1) = _
  rw [average,prefixAvg,smul_smul,Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one]
  congr 1
  field_simp
  ring

theorem average_extract {f : ℕ → E} {x : E} (h : Tendsto (average f) atTop (𝓝 x)) :
    Tendsto f atTop (𝓝 x) := by
  have hh := (prefix_tendsto h).comp (Nat.tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have ht := ((hh.comp (tendsto_add_atTop_nat 1)).const_smul (2:ℝ)).sub hh
  rw [two_smul,add_sub_cancel_left] at ht
  exact ht.congr' (Eventually.of_forall (recover f))

theorem logAvg_extract {f : ℕ → ℂ} {x : ℂ} (h : Tendsto (logAvg f) atTop (𝓝 x)) :
    Tendsto f atTop (𝓝 x) := by
  apply average_extract
  apply h.congr'
  filter_upwards with N
  simp only [logAvg,average,logSum,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast]

end Dynamics.ThreeDot
