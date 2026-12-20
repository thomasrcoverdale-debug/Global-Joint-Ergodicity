import Mixed.Unrounded

/-! # Positive-time cancellation before taking floors

The hypothesis below is the nonnegative-shifts fragment of FMK Theorem 1.4.
The initial time in the real-to-integer transfer is handled by translation
of the means of a sequence of phases of unit norm. -/

open Filter Topology Finset Dynamics.Kuca
noncomputable section
namespace Mixed

/-- Theorem 1.4 for nonnegative shifts, taken as an external hypothesis.
The samples are real and the summation times range from one through N. -/
def FMK14 : Prop :=
  ∀ c : ℝ, 0 < c → c < 1 / 2 →
    ∀ m : ℕ, ∀ a : Fin m → ℕ, Function.Injective a →
    ∀ t : Fin m → ℝ, t ≠ 0 →
    Tendsto (fun N : ℕ => (∑ n ∈ range N, Complex.exp
      ((↑(∑ i, t i * ((n + 1 + a i : ℕ) : ℝ) ^ ((Real.log (n + 1 + a i : ℕ)) ^ c)) : ℂ) *
        (2 * (Real.pi : ℂ) * Complex.I))) / (N : ℂ)) atTop (𝓝 0)

/-- Move from positive-time means to the zero-based means used in `RealShifts`. -/
theorem FMK14.realShifts (h : FMK14) {c : ℝ} (hc : 0 < c) (hc' : c < 1 / 2) :
    RealShifts c := by
  intro m a ha t ht
  let y (n : ℕ) := wave (∑ i, t i * ((n + a i : ℕ) : ℝ) ^ ((Real.log (n + a i : ℕ)) ^ c))
  have pos : Tendsto (fun N => mean N (fun n => y (n + 1))) atTop (𝓝 0) :=
    h c hc hc' m a ha t ht
  have diff := mean_translate (L := id) tendsto_id (x := fun _ => y)
    (fun _ _ => (wave_norm _).le) 1
  change Tendsto (fun N => mean N y) atTop (𝓝 0)
  simpa only [id_eq, sub_sub_cancel, sub_zero] using pos.sub diff

end Mixed
