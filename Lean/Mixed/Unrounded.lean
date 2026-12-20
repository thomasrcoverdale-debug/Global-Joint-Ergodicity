import Mixed.Numerical
import Dynamics.EightFamiliesStatements

/-! # An alternative analytic input before taking floors

Real cancellation for arbitrary distinct nonnegative shifts suffices. This uses
the real-to-integer transfer from v8, independently of the hypothesis `FMK41`.
-/

open Dynamics.Kuca Dynamics.JointRotation.Sequences
noncomputable section
namespace Mixed

/-- For each finite list of distinct shifts, assume cancellation of every nonzero
real linear combination of the underlying real samples. The means in
`RealCancellation` use indices zero through `N - 1`. -/
def RealShifts (c : ℝ) : Prop :=
  ∀ m : ℕ, ∀ a : Fin m → ℕ, Function.Injective a →
    RealCancellation (fun i n =>
      ((n + a i : ℕ) : ℝ) ^ ((Real.log (n + a i : ℕ)) ^ c))

/-- After taking floors the phase tests hold at positive times, including for
nontrivial rational frequencies. -/
theorem RealShifts.all_phases {c : ℝ} (h : RealShifts c) {m : ℕ} (a : Fin m → ℕ)
    (ha : Function.Injective a) :
    AllPhases (fun i n => (superTime c (n + a i) : ℤ)) := by
  have floor_eq (n : ℕ) : (superTime c n : ℤ) =
      ⌊(n : ℝ) ^ ((Real.log n) ^ c)⌋ :=
    Int.natCast_floor_eq_floor (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  simp_rw [floor_eq]
  exact (allPhases_iff _).mpr (shift_cancellation (h m a ha).cancels)

/-- Restrict to the consecutive shifts needed by the ergodic argument. -/
theorem RealShifts.shifts {c : ℝ} (h : RealShifts c) :
    ShiftCancellation (superTime c) :=
  fun _ => h.all_phases Fin.val Fin.val_injective

end Mixed
