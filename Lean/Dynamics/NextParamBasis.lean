import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Module.Rat
import Mathlib.Tactic.NormNum

/-! From arbitrary real lifts of a finite list to a rationally independent
tuple modulo one. A single positive progression clears all denominators. -/
noncomputable section
open Module Finset
open scoped Classical
namespace Dynamics.Joint.Strip.Labels.Param

variable {A I J : Type} [Fintype A] [Fintype I]

def Nonresonant (θ : I → ℝ) : Prop :=
  ∀ (n : I → ℤ) (k : ℤ), (∑ i, n i • θ i) = k • (1:ℝ) → n = 0

private theorem independent_part (b : Basis J ℚ ℝ) (j : J) (hj : b j = 1)
    (s : Finset J) (hs : j ∉ s) : Nonresonant (fun i : s => b i.val) := by
  intro n k h
  funext i
  rw [← hj] at h
  have hx := congrArg (b.coord i.val) h
  rw [map_sum, map_zsmul, Basis.coord_apply, b.repr_self_apply,
    if_neg (show j ≠ i.val from fun e => hs (e.symm ▸ i.property)),smul_zero,
    sum_eq_single i] at hx
  · rw [map_zsmul, Basis.coord_apply, b.repr_self_apply,if_pos rfl,zsmul_eq_mul,mul_one] at hx
    exact_mod_cast hx
  · intro t _ ht
    rw [map_zsmul, Basis.coord_apply, b.repr_self_apply,
      if_neg (show t.val ≠ i.val from fun e => ht (Subtype.ext e)),smul_zero]
  · simp

private theorem rational_coordinates (u : A → ℝ) (b : Basis J ℚ ℝ) (j : J)
    (hj : b j = 1) :
    ∃ (I : Type) (_ : Fintype I) (θ : I → ℝ) (r : A → ℚ) (c : A → I → ℚ),
      Nonresonant θ ∧ ∀ a, u a = r a • (1:ℝ) + ∑ i, c a i • θ i := by
  let t := univ.biUnion (fun a => (b.repr (u a)).support)
  let s := t.erase j
  refine ⟨s,inferInstance,fun i : s => b i.val,fun a => b.repr (u a) j,
    fun a i => b.repr (u a) i.val,independent_part b j hj s (by simp [s]),?_⟩
  intro a
  have hsub : (b.repr (u a)).support ⊆ insert j s := by
    intro x hx
    by_cases e : x = j
    · exact mem_insert.mpr (Or.inl e)
    · exact mem_insert.mpr (Or.inr (mem_erase.mpr ⟨e,mem_biUnion.mpr ⟨a,mem_univ a,hx⟩⟩))
  have he := (b.linearCombination_repr (u a)).symm
  rw [Finsupp.linearCombination_apply, Finsupp.sum, sum_subset hsub,
    sum_insert (show j ∉ s from by simp [s]),hj,← sum_attach] at he
  · exact he
  · intro i _ hi
    rw [(not_ne_iff.mp (mt Finsupp.mem_support_iff.mpr hi)),zero_smul]

private theorem common_denominator (c : I → ℚ) :
    ∃ q : ℤ, 0 < q ∧ ∀ i, ∃ n : ℤ, (q:ℚ) * c i = (n:ℚ) := by
  let d := fun i => (c i).den
  have hp : 0 < ∏ i, d i :=
    Nat.pos_of_ne_zero (prod_ne_zero_iff.mpr fun i _ => (c i).den_nz)
  refine ⟨↑(∏ i, d i),Int.ofNat_pos.mpr hp,fun i => ?_⟩
  obtain ⟨k,hk⟩ := dvd_prod_of_mem d (mem_univ i)
  refine ⟨k * (c i).num,?_⟩
  rw [Int.cast_natCast,hk,Nat.cast_mul,mul_comm (d i : ℚ),mul_assoc,
    Int.cast_mul,Int.cast_natCast]
  exact congrArg _ (c i).den_mul_eq_num

theorem integer_coordinates (u : A → ℝ) :
    ∃ (I : Type) (_ : Fintype I) (θ : I → ℝ) (q : ℤ) (k : A → ℤ) (n : A → I → ℤ),
      0 < q ∧ Nonresonant θ ∧ ∀ a, q • u a = k a • (1:ℝ) + ∑ i, n a i • θ i := by
  have hs := LinearIndepOn.id_singleton ℚ (one_ne_zero : (1 : ℝ) ≠ 0)
  let b := Basis.extend hs
  let j : hs.extend (Set.subset_univ _) := ⟨1, Basis.subset_extend hs (Set.mem_singleton _)⟩
  obtain ⟨I,fin,θ,r,c,nd,eq⟩ := rational_coordinates u b j (Basis.extend_apply_self hs j)
  obtain ⟨q,hq,m⟩ := common_denominator (fun p : A × Option I =>
    p.2.elim (r p.1) (c p.1))
  choose z hz using m
  refine ⟨I,fin,θ,q,fun a => z (a,none),fun a i => z (a,some i),hq,nd,fun a => ?_⟩
  have scale (w : ℝ) (y : ℚ) (m : ℤ) (e : (q:ℚ)*y = m) :
      q • (y • w) = m • w := by
    rw [← Int.cast_smul_eq_zsmul ℚ,smul_smul,e,Int.cast_smul_eq_zsmul]
  rw [eq a,smul_add,Finset.smul_sum,scale 1 (r a) (z (a,none)) (hz (a,none))]
  exact congrArg (_ + ·) (sum_congr rfl fun i _ => scale (θ i) (c a i) (z (a,some i)) (hz (a,some i)))

end Dynamics.Joint.Strip.Labels.Param
