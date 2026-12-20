import Dynamics.JRoundBase
import Mathlib.Analysis.Normed.Group.AddCircle
open Filter MeasureTheory Topology
open scoped BigOperators ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation
open Dynamics.Joint.Strip
open scoped Classical Function
variable {J ι : Type} [Fintype J]

omit [Fintype J] in
theorem vert_error (c : Coordinates J) (M : ℕ)
    (e : J ↪ ι ⊕ ι) (n : PairTimes ι) (v : Grid c)
    (h : ∀ j, readSlots e n j = c.d j + c.q j * ((Multiplicative.toAdd v) j).1)
    (j : J) (i : c.I j) :
    Multiplicative.toAdd (vertWalk c M e n) j i - Multiplicative.toAdd (vertCenter c M v) j i =
      (stripMap (c.θ j) (Multiplicative.toAdd v j) i : AddCircle (M:ℝ)) := by
  have hq : (c.q j:ℝ) ≠ 0 := by exact_mod_cast (c.pos j).ne'
  simp only [vertWalk, vertCenter, toAdd_ofAdd, ← AddCircle.coe_sub]
  congr 1
  rw [h j]
  simp only [Int.cast_add, Int.cast_mul, stripMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  field_simp
  ring

theorem vert_near_of_strip (c : Coordinates J) (M : ℕ) [NeZero M]
    (e : J ↪ ι ⊕ ι) (n : PairTimes ι) (v : Grid c)
    (h : ∀ j, readSlots e n j = c.d j + c.q j * ((Multiplicative.toAdd v) j).1)
    {δ : ℝ} (hd : 0 < δ)
    (sm : ∀ j, ‖stripMap (c.θ j) ((Multiplicative.toAdd v) j)‖ < δ) :
    dist (vertWalk c M e n) (vertCenter c M v) < δ := by
  change dist (Multiplicative.toAdd (vertWalk c M e n))
    (Multiplicative.toAdd (vertCenter c M v)) < δ
  apply (dist_pi_lt_iff hd).mpr
  intro j
  apply (dist_pi_lt_iff hd).mpr
  intro i
  rw [dist_eq_norm, vert_error c M e n v h]
  exact lt_of_le_of_lt QuotientAddGroup.norm_mk_le_norm ((pi_norm_lt_iff hd).mp (sm j) i)

theorem vert_near (c : Coordinates J) (M : ℕ) [NeZero M]
    (e : J ↪ ι ⊕ ι) (n : PairTimes ι) (v : Grid c) (h : Narrow c e n v) :
    dist (vertWalk c M e n) (vertCenter c M v) < 1/4 :=
  vert_near_of_strip c M e n v h.1 (by norm_num) h.2

omit [Fintype J] in
theorem vert_shift (c : Coordinates J) (M : ℕ) [NeZero M] (u v : Grid c) :
    vertCenter c M (u*v) = (vertCenter c M u / vertCenter c M 1) * vertCenter c M v := by
  apply Multiplicative.toAdd.injective
  funext j i
  simp only [vertCenter, toAdd_mul, toAdd_ofAdd, toAdd_div, toAdd_one,
    Pi.add_apply, Pi.sub_apply, Pi.zero_apply, Prod.snd_add, Prod.snd_zero,
    Int.cast_add, Int.cast_zero, AddCircle.coe_add, AddCircle.coe_zero]
  abel

theorem vert_close (c : Coordinates J) (M : ℕ) [NeZero M] (v w : Grid c)
    (h : dist (vertCenter c M v) (vertCenter c M w) < 1) :
    ∀ j i, ‖((((Multiplicative.toAdd w j).2 i - (Multiplicative.toAdd v j).2 i : ℤ) : ℝ) :
      AddCircle (M : ℝ))‖ < 1 := by
  intro j i
  change dist (Multiplicative.toAdd (vertCenter c M v))
    (Multiplicative.toAdd (vertCenter c M w)) < 1 at h
  have hi := (dist_pi_lt_iff zero_lt_one).mp ((dist_pi_lt_iff zero_lt_one).mp h j) i
  rw [dist_eq_norm_sub'] at hi
  rw [Int.cast_sub, AddCircle.coe_sub]
  simpa only [vertCenter, toAdd_ofAdd, AddCircle.coe_add, add_sub_add_left_eq_sub] using hi

end Dynamics.JointRotation
