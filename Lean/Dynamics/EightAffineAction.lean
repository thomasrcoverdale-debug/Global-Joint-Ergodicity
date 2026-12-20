import Dynamics.JAInvariant
import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-! # The action on the characters of a compact abelian group

Commutation of the linear parts suffices for commutation of their pullbacks.
No compatibility between the translation terms is needed. -/

noncomputable section
namespace Dynamics.JointRotation.Affine

def chars (K : Type) [AddCommGroup K] [TopologicalSpace K] : Subgroup (K → Circle) where
  carrier := {m | Continuous m ∧ ∀ x y, m (x+y) = m x * m y}
  one_mem' := ⟨continuous_const, fun _ _ => (one_mul _).symm⟩
  mul_mem' := by
    intro m n hm hn
    exact ⟨hm.1.mul hn.1, fun x y => by
      simp only [Pi.mul_apply, hm.2 x y, hn.2 x y]
      exact mul_mul_mul_comm _ _ _ _⟩
  inv_mem' := by
    intro m hm
    exact ⟨hm.1.inv, fun x y => by simp only [Pi.inv_apply, hm.2 x y, mul_inv_rev, mul_comm]⟩

abbrev D (K : Type) [AddCommGroup K] [TopologicalSpace K] := Additive (chars K)

variable {K : Type} [AddCommGroup K] [TopologicalSpace K]

def eval (m : D K) (x : K) : Circle := m.toMul.val x

theorem value (m : D K) (x y : K) : eval m (x+y) = eval m x * eval m y :=
  m.toMul.property.2 x y

theorem label (m n : D K) (x : K) : eval (m+n) x = eval m x * eval n x := rfl

theorem ext {m n : D K} (h : ∀ x, eval m x = eval n x) : m = n :=
  congrArg Additive.ofMul (Subtype.ext (funext h) : m.toMul = n.toMul)

theorem sep (m : D K) (h : m ≠ 0) : ∃ x, eval m x ≠ 1 := by
  by_contra! e
  exact h (ext e)

theorem cont (m : D K) : Continuous (fun x => (eval m x : ℂ)) :=
  (continuous_subtype_val : Continuous fun z : Circle => (z : ℂ)).comp m.toMul.property.1

def pre (A : K ≃ₜ+ K) (m : D K) : D K :=
  Additive.ofMul ⟨eval m ∘ A, (m.toMul.property.1 : Continuous (eval m)).comp A.continuous,
    fun x y => by simp only [Function.comp_apply, map_add, value]⟩

def lift (A : K ≃ₜ+ K) : AddAut (D K) where
  toFun := pre A
  invFun := pre A.symm
  left_inv m := ext fun x => congrArg (eval m) (A.apply_symm_apply x)
  right_inv m := ext fun x => congrArg (eval m) (A.symm_apply_apply x)
  map_add' _ _ := rfl

theorem lift_commute (A B : K ≃ₜ+ K) (comm : ∀ x, A (B x) = B (A x)) :
    lift A * lift B = lift B * lift A :=
  AddEquiv.ext fun m => ext fun x => congrArg (eval m) (comm x).symm

theorem dual (A : K ≃ₜ+ K) (v : D K) (x : K) :
    eval v (A x) = eval ((lift A) • v) x := rfl

end Dynamics.JointRotation.Affine
