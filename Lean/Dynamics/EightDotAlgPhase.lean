import Dynamics.EightDotAlg
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! # Separation of frequencies by explicit sign characters

A linear coordinate on the ambient rational function field over F₂
restricts to an additive map on the countable frequency ring. -/
open scoped Classical
noncomputable section
namespace Dynamics.ThreeDot
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 1800

def sign (z : ZMod 2) : Circle :=
  if z = 0 then 1 else ⟨-1,mem_sphere_zero_iff_norm.mpr (by simp)⟩

theorem sign_add (a b : ZMod 2) : sign (a+b) = sign a * sign b := by
  have cases' : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases cases' a with rfl|rfl
  · simp [sign]
  rcases cases' b with rfl|rfl
  · simp [sign]
  rw [show (1:ZMod 2) + 1 = 0 by decide]
  apply Subtype.ext
  simp [sign]

theorem sign_ne {a : ZMod 2} (ne : a ≠ 0) : sign a ≠ 1 := by
  intro h
  have eq := congrArg (fun x : Circle => (x : ℂ)) h
  rw [sign,if_neg ne] at eq
  change (-1:ℂ) = 1 at eq
  norm_num at eq

theorem exists_phase (a : K) (ha : a ≠ 0) :
    ∃ x : K → Circle, (∀ i j, x (i+j) = x i * x j) ∧ x a ≠ 1 := by
  let b := Basis.ofVectorSpace (ZMod 2) Ambient
  obtain ⟨i,hi⟩ : ∃ i, (b.repr (a : Ambient)) i ≠ 0 := by
    by_contra! h
    apply ha
    apply Subtype.ext
    change (a : Ambient) = 0
    apply b.repr.injective
    rw [map_zero]
    exact Finsupp.ext fun i => h i
  refine ⟨fun j => sign ((b.repr (j : Ambient)) i),?_,sign_ne hi⟩
  intro j k
  change sign ((b.repr ((j : Ambient) + (k : Ambient))) i) = _
  rw [map_add,Finsupp.add_apply,sign_add]

end Dynamics.ThreeDot
