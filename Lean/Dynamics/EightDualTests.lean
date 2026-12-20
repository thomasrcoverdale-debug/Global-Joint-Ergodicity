import Dynamics.EightDualSums
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Algebra.Ring.AddAut

/-! # Eventual character independence for a transformation and for its product -/
open MeasureTheory Filter Topology
open scoped Classical
noncomputable section
namespace Dynamics.ThreeDot
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1700

variable {R : Type} [AddCommGroup R]

theorem ev_system (R : Type) [AddCommGroup R] : Waves.System (@ev R _) := by
  refine ⟨ev_cont,ev_zero,ev_add,ev_neg,?_⟩
  intro x y hxy
  obtain ⟨a,ha⟩ := Function.ne_iff.mp (show x.val ≠ y.val from mt Subtype.ext hxy)
  exact ⟨a,Circle.coe_injective.ne ha⟩

def duo (a : R × R) (x : dual R × dual R) : ℂ :=
  ev a.1 x.1 * ev a.2 x.2

theorem duo_system (R : Type) [AddCommGroup R] : Waves.System (@duo R _) := by
  refine ⟨fun a => ((ev_cont a.1).comp continuous_fst).mul ((ev_cont a.2).comp continuous_snd),
    ?_,?_,?_,?_⟩
  · intro x
    simp [duo,ev_zero]
  · intro a b x
    simp only [duo,Prod.fst_add,Prod.snd_add,ev_add]
    ring
  · intro a x
    simp only [duo,Prod.fst_neg,Prod.snd_neg,ev_neg,star_mul,mul_comm]
  · intro x y ne
    by_cases h : x.1 = y.1
    · obtain ⟨b,hb⟩ := (ev_system R).sep x.2 y.2 (fun eq => ne (Prod.ext h eq))
      exact ⟨(0,b),by simpa [duo,ev_zero] using hb⟩
    · obtain ⟨b,hb⟩ := (ev_system R).sep x.1 y.1 h
      exact ⟨(b,0),by simpa [duo,ev_zero] using hb⟩

def Escapes (f : AddAut R) : Prop :=
  ∀ a b : R, a ≠ 0 → ∀ᶠ n : ℕ in atTop, (f ^ n) a ≠ b

theorem ev_fact (sep : Separates R) {f : AddAut R} (hf : Escapes f) (a b : R) :
    Factorizes (haar R) (fun n => ⇑(pull f ^ n)) (fun _ => id) (ev a) (ev b) := by
  by_cases h : a = 0
  · simp [h,ev_zero,Factorizes]
  filter_upwards [hf a (-b) h] with n hn
  have e : (f ^ n) a + b ≠ 0 := fun eq => hn (eq_neg_of_add_eq_zero_left eq)
  simp only [id_eq,ev_pow,← ev_add,ev_integral sep,if_neg h,if_neg e,zero_mul]

theorem prod_pow {X : Type} (u v : Equiv.Perm X) (n : ℕ) (x : X × X) :
    (u.prodCongr v ^ n : Equiv.Perm (X × X)) x = ((u^n) x.1,(v^n) x.2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',pow_succ',pow_succ',Equiv.Perm.mul_apply,ih]
    rfl

theorem duo_fact (sep : Separates R) {f g : AddAut R} (hf : Escapes f) (hg : Escapes g)
    (a b : R × R) : Factorizes ((haar R).prod (haar R))
      (fun n => ⇑(((pull f).prodCongr (pull g) : Equiv.Perm _) ^ n))
      (fun _ => id) (duo a) (duo b) := by
  filter_upwards [ev_fact sep hf a.1 b.1,ev_fact sep hg a.2 b.2] with n hu hv
  have eq (x : dual R × dual R) :
      duo a ((((pull f).prodCongr (pull g) : Equiv.Perm _) ^ n) x) * duo b x =
      (ev a.1 ((pull f ^ n) x.1) * ev b.1 x.1) * (ev a.2 ((pull g ^ n) x.2) * ev b.2 x.2) := by
    rw [prod_pow]
    simp only [duo]
    ring
  simp only [id_eq,eq]
  simp only [id_eq] at hu hv
  rw [integral_prod_mul (fun x => ev a.1 ((pull f ^ n) x) * ev b.1 x)
    (fun x => ev a.2 ((pull g ^ n) x) * ev b.2 x),hu,hv]
  unfold duo
  rw [integral_prod_mul (ev a.1) (ev a.2),integral_prod_mul (ev b.1) (ev b.2)]
  ring

end Dynamics.ThreeDot
