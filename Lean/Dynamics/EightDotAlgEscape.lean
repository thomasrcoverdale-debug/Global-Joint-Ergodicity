import Dynamics.EightDotAlgTriple

/-! # All four directions escape on every nonzero frequency

Evaluation of polynomial identities at zero or one suffices to distinguish
the powers of both units from each other and from the identity. -/
open Polynomial Filter
open scoped Classical
noncomputable section
namespace Dynamics.ThreeDot
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 1800

theorem distinct (n : ℕ) (hn : n ≠ 0) :
    ux^n ≠ 1 ∧ vx^n ≠ 1 ∧ ux^n ≠ vx^n := by
  have hu : ((ux^n : Kˣ) : K) = u^n := Units.val_pow_eq_pow_val ux n
  have hv : ((vx^n : Kˣ) : K) = v^n := Units.val_pow_eq_pow_val vx n
  have eu : (((ux^n : Kˣ) : K) : Ambient) = emb (X^n) := by
    rw [hu,map_pow]
    rfl
  have ev : (((vx^n : Kˣ) : K) : Ambient) = emb ((1+X)^n) := by
    rw [hv,map_pow,← v_cast]
    rfl
  have e1 : (((1:Kˣ) : K) : Ambient) = emb 1 := (map_one emb).symm
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_⟩
  · rw [h,e1] at eu
    have hp := (RatFunc.algebraMap_injective (ZMod 2)) eu
    have := congrArg (eval (0:ZMod 2)) hp
    simp [zero_pow hn] at this
  · rw [h,e1] at ev
    have hp := (RatFunc.algebraMap_injective (ZMod 2)) ev
    have := congrArg (eval (1:ZMod 2)) hp
    simp [CharTwo.add_self_eq_zero,zero_pow hn] at this
  · rw [h,ev] at eu
    have hp := (RatFunc.algebraMap_injective (ZMod 2)) eu
    have := congrArg (eval (0:ZMod 2)) hp
    simp [zero_pow hn] at this

theorem escape_unit (z : Kˣ) (inf : ∀ n : ℕ, n ≠ 0 → z^n ≠ 1)
    (a b : K) (ha : a ≠ 0) : ∀ᶠ n : ℕ in atTop, (AddAut.mulLeft z ^ n) a ≠ b := by
  by_cases h : ∃ m : ℕ, (AddAut.mulLeft z ^ m) a = b
  · obtain ⟨m,rfl⟩ := h
    filter_upwards [eventually_gt_atTop m] with n hn eq
    rw [powers,powers] at eq
    have e : z^n = z^m := Units.ext (by
      rw [Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val]
      exact mul_right_cancel₀ ha eq)
    apply inf (n-m) (Nat.sub_ne_zero_of_lt hn)
    apply mul_left_cancel (a := z^m)
    rw [← pow_add,Nat.add_sub_of_le hn.le,e,mul_one]
  · exact Eventually.of_forall (fun n e => h ⟨n,e⟩)

theorem escapes (f : AddAut K)
    (hf : f = au ∨ f = av ∨ f = au * av⁻¹ ∨ f = av * au⁻¹)
    (a b : K) (ha : a ≠ 0) : ∀ᶠ n : ℕ in atTop, (f^n) a ≠ b := by
  rcases hf with rfl|rfl|rfl|rfl
  · exact escape_unit ux (fun n hn => (distinct n hn).1) a b ha
  · exact escape_unit vx (fun n hn => (distinct n hn).2.1) a b ha
  · rw [au,av,← map_inv,← map_mul]
    refine escape_unit _ (fun n hn => ?_) a b ha
    rw [mul_pow,inv_pow,Ne,mul_inv_eq_one]
    exact (distinct n hn).2.2
  · rw [au,av,← map_inv,← map_mul]
    refine escape_unit _ (fun n hn => ?_) a b ha
    rw [mul_pow,inv_pow,Ne,mul_inv_eq_one]
    exact (distinct n hn).2.2.symm

end Dynamics.ThreeDot
