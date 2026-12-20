import Dynamics.EightFamiliesResidues
import Dynamics.EightFamiliesApplications

/-! # Conditional empirical measures on residue classes
Zero-mass initial terms are assigned the point mass at zero. The choice
becomes irrelevant because the retained mass converges to a positive
number. The conditional laws count all occurrences of repeated times. -/
open Filter MeasureTheory Topology Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Sequences.Residues
open Kuca Diagonal Convergence
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 2000

variable {ι : Type} [Fintype ι] {a : ι → ℕ → ℤ} {q : ι → ℕ}
    {r : ∀ i, Fin (q i)}

def positions (a : ι → ℕ → ℤ) {q : ι → ℕ} (r : ∀ i, Fin (q i)) (N : ℕ) :=
  (range N).filter fun n => hit a q r (n+1)

def weight (a : ι → ℕ → ℤ) {q : ι → ℕ} (r : ∀ i, Fin (q i)) (N : ℕ) : ℂ :=
  ((positions a r N).card:ℂ) / (N:ℂ)

def conditional (a : ι → ℕ → ℤ) {q : ι → ℕ} (r : ∀ i, Fin (q i)) (N : ℕ)
    (m : Times ι) : ℝ :=
  if (positions a r N).Nonempty then
    ∑ n ∈ positions a r N,
      if m = rows (divided a q) n then ((positions a r N).card : ℝ)⁻¹ else 0
  else if m = 0 then 1 else 0

theorem law (N : ℕ) : Law (conditional a r N) := by
  unfold conditional
  split_ifs with h
  · refine ⟨fun m => sum_nonneg fun _ _ => by split <;> positivity,?_⟩
    have pc := Finset.card_pos.mpr h
    have hs := hasSum_sum (s := positions a r N) (fun n _ =>
      hasSum_ite_eq (rows (divided a q) n) ((positions a r N).card:ℝ)⁻¹)
    rw [sum_const,nsmul_eq_mul,mul_inv_cancel₀ (by positivity)] at hs
    exact hs
  exact ⟨fun m => by by_cases hm : m = 0 <;> simp [hm],hasSum_ite_eq _ _⟩

theorem apply_weight {N : ℕ} (hN : (positions a r N).Nonempty) (g : Times ι → ℂ) :
    weight a r N * (∑' m, (conditional a r N m:ℂ) * g m) =
      mean N (fun n => if hit a q r (n+1) then g (rows (divided a q) n) else 0) := by
  let d := ((positions a r N).card:ℂ)
  have hd : d ≠ 0 := Nat.cast_ne_zero.mpr (card_pos.mpr hN).ne'
  let v (n : ℕ) (m : Times ι) :=
    (((if m = rows (divided a q) n then ((positions a r N).card:ℝ)⁻¹ else 0):ℝ):ℂ) * g m
  have hs (n : ℕ) : HasSum (v n) (d⁻¹ * g (rows (divided a q) n)) := by
    simpa [v,d] using hasSum_single (f := v n) (rows (divided a q) n)
      (fun m hm => by simp [v,hm])
  have e := (hasSum_sum (s := positions a r N) (fun n _ => hs n)).tsum_eq
  simp only [conditional,if_pos hN,Complex.ofReal_sum,sum_mul,mean]
  conv_rhs => rw [← sum_filter]
  change weight a r N * (∑' m, ∑ n ∈ positions a r N, v n m) =
    (∑ n ∈ positions a r N, g (rows (divided a q) n)) / (N:ℂ)
  rw [e,← mul_sum]
  change d / (N:ℂ) * _ = _
  rw [div_mul_eq_mul_div,mul_inv_cancel_left₀ hd]

theorem weight_tendsto (h : Fourier a) (hq : ∀ i, 0 < q i) (r : ∀ i, Fin (q i)) :
    Tendsto (weight a r) atTop (𝓝 (mass q)) := by
  have t := restricted h q hq r 1
  simpa [mean,← sum_filter,weight,positions] using t

theorem mass_ne (hq : ∀ i, 0 < q i) : mass q ≠ 0 :=
  inv_ne_zero (prod_ne_zero_iff.mpr fun i _ => Nat.cast_ne_zero.mpr (hq i).ne')

theorem eventual (h : Fourier a) (hq : ∀ i, 0 < q i) (r : ∀ i, Fin (q i)) :
    ∀ᶠ N in atTop, (positions a r N).Nonempty := by
  filter_upwards [(weight_tendsto h hq r).eventually_ne (mass_ne hq)] with N hN
  by_contra hn
  simp [weight,not_nonempty_iff_eq_empty.mp hn] at hN

theorem cancellation (h : Fourier a) (hq : ∀ i, 0 < q i) (r : ∀ i, Fin (q i)) :
    Cancels (conditional a r) := by
  intro z hz
  have t := (restricted h q hq r z).div (weight_tendsto h hq r) (mass_ne hq)
  rw [if_neg hz,zero_div] at t
  refine t.congr' ?_
  filter_upwards [eventual h hq r,(weight_tendsto h hq r).eventually_ne (mass_ne hq)] with N hn hw
  have e := apply_weight hn (fun m => ∏ i, (z i : ℂ)^m i)
  exact (congrArg (· / weight a r N) e.symm).trans (mul_div_cancel_left₀ _ hw)

end Dynamics.JointRotation.Sequences.Residues
