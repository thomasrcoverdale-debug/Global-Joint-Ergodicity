import Dynamics.EightPhases

/-! # Numerical input for the superpolynomial sequence

`FMK41` states the nonnegative-shifts fragment used here as a hypothesis.
The reduction to consecutive shifts below is independent of the analytic proof.
-/

open Filter Topology Finset Dynamics.JointRotation.Sequences
noncomputable section
namespace Mixed

/-- Cancellation for every finite consecutive block of shifts, starting at zero. -/
def ShiftCancellation (d : ℕ → ℕ) : Prop :=
  ∀ m : ℕ, AllPhases (fun (j : Fin m) n => (d (n + j.val) : ℤ))

/-- Positive-time samples, with the total Lean convention at zero. -/
def superTime (c : ℝ) (n : ℕ) : ℕ := ⌊(n : ℝ) ^ ((Real.log n) ^ c)⌋₊

/-- The nonnegative-shifts fragment of Proposition 4.1, taken as an external hypothesis.
The sum starts at time one and allows any real frequencies with a nonintegral entry. -/
def FMK41 : Prop :=
  ∀ c : ℝ, 0 < c → c < 1 / 2 →
    ∀ m : ℕ, ∀ a : Fin m → ℕ, Function.Injective a →
    ∀ t : Fin m → ℝ, (∃ i, ∀ k : ℤ, t i ≠ (k : ℝ)) →
    Tendsto (fun N : ℕ => (∑ n ∈ range N, Complex.exp
      ((↑(∑ i, (superTime c (n + 1 + a i) : ℝ) * t i) : ℂ) *
        (2 * (Real.pi : ℂ) * Complex.I))) / (N : ℂ)) atTop (𝓝 0)

/-- Consecutive shifts satisfy the phase hypothesis for the ergodic argument. -/
theorem FMK41.shifts (h : FMK41) {c : ℝ} (hc : 0 < c) (hc' : c < 1 / 2) :
    ShiftCancellation (superTime c) := by
  intro m t ht ht0
  obtain ⟨i, hi⟩ : ∃ i, t i ≠ 0 := by
    by_contra! he
    exact ht0 (funext he)
  have hni : ∀ k : ℤ, t i ≠ (k : ℝ) := by
    intro k hk
    have hki := ht i
    rw [hk] at hki hi
    have hk0 : 0 ≤ k := by exact_mod_cast hki.1
    have hk1 : k < 1 := by exact_mod_cast hki.2
    exact hi (by simp [show k = 0 by omega])
  simpa only [Int.cast_natCast] using h c hc hc' m Fin.val Fin.val_injective t ⟨i, hni⟩

end Mixed
