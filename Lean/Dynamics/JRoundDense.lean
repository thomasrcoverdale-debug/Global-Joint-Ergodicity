import Dynamics.JRoundBase

open Filter MeasureTheory Topology
open scoped BigOperators Classical Function
noncomputable section
namespace Dynamics.JointRotation

open Dynamics.Joint.Strip
variable {J ι : Type}

private theorem phase_shift (M : ℕ) (r q u w : ℤ) (hq : 0 < q) (t : ℝ) :
    (((((r+q*M*u:ℤ):ℝ) * (t / q) : ℝ) : AddCircle (M:ℝ))) =
      ((r*(t/q) + M*((u:ℝ)*t - (w:ℝ)) : ℝ) : AddCircle (M:ℝ)) := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  refine ⟨w,?_⟩
  rw [zsmul_eq_mul]
  push_cast
  have hn : (q:ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  field_simp
  ring

/-- The simultaneous residue/phase walk is dense. On each residue fibre,
times r + q M u give the image of the product of the dense strip maps. -/
theorem round_dense (c : Coordinates J) (M : ℕ) [NeZero M] (e : J ↪ ι ⊕ ι)
    [TopologicalSpace (Res (mods c M))] :
    DenseRange (fun n : PairTimes ι => (addrWalk c M e n, vertWalk c M e n)) := by
  rintro ⟨x,y⟩
  let r := fun j => ((Multiplicative.toAdd (x j)).val : ℤ)
  let a := fun j i => (r j : ℝ) * (c.θ j i / (c.q j : ℝ))
  let f : (∀ j, c.I j → ℝ) → Vert c M := fun z =>
    Multiplicative.ofAdd fun j i => ((a j i + M * z j i : ℝ) : AddCircle (M:ℝ))
  have hcont : Continuous (fun z => (x,f z)) := by
    refine continuous_const.prodMk ?_
    change Continuous (fun z : ∀ j, c.I j → ℝ =>
      fun j i => ((a j i + M * z j i : ℝ) : AddCircle (M:ℝ)))
    refine continuous_pi fun j => continuous_pi fun i => ?_
    exact (AddCircle.continuous_mk' (M:ℝ)).comp
      (continuous_const.add (continuous_const.mul
        ((continuous_apply i).comp (continuous_apply j))))
  have hM : (M:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne M
  have repr (j) (i) : ∃ t : ℝ, (t : AddCircle (M:ℝ)) = Multiplicative.toAdd y j i :=
    QuotientAddGroup.mk_surjective _
  choose t ht using repr
  let z : ∀ j, c.I j → ℝ := fun j i => (t j i - a j i) / M
  have hf : f z = y := by
    apply Multiplicative.ofAdd.symm.injective
    funext j i
    change ((a j i + (M:ℝ) * ((t j i - a j i) / M) : ℝ) : AddCircle (M:ℝ)) = _
    rw [mul_div_cancel₀ _ hM, add_sub_cancel]
    exact ht j i
  have hd : DenseRange (fun u : ∀ j, Joint.Strip.Lattice (c.I j) =>
      fun j => stripMap (c.θ j) (u j)) := DenseRange.piMap c.dense
  rw [← hf]
  refine closure_mono ?_ (mem_closure_image (f := fun w => (x, f w)) (x := z) hcont.continuousAt (hd z))
  rintro _ ⟨_,⟨u,rfl⟩,rfl⟩
  let k := fun j => r j + c.q j * M * (u j).1
  let s := Function.extend e k (fun _ => 0)
  let n : PairTimes ι := (fun i => s (.inl i),fun i => s (.inr i))
  have eq (j) : readSlots e n j = k j := by
    calc
      _ = s (e j) := by unfold readSlots slot; cases e j <;> rfl
      _ = _ := e.injective.extend_apply _ _ _
  refine ⟨n,Prod.ext ?_ ?_⟩
  · funext j
    change Multiplicative.ofAdd ((readSlots e n j : ℤ) : ZMod (mods c M j)) = x j
    rw [eq]
    have h : (r j : ZMod (mods c M j)) = (k j : ZMod (mods c M j)) := by
      rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
      dsimp [mods,k]
      rw [Nat.cast_mul, Int.toNat_of_nonneg (c.pos j).le,add_sub_cancel_left]
      exact dvd_mul_right _ _
    haveI : NeZero (mods c M j) := ⟨mul_ne_zero (by have hq := c.pos j; omega : (c.q j).toNat ≠ 0)
      (NeZero.ne M)⟩
    rw [← h]
    simp [r]
  · apply Multiplicative.ofAdd.symm.injective
    funext j i
    change ((↑(readSlots e n j) * (c.θ j i / (c.q j:ℝ)) : ℝ) : AddCircle (M:ℝ)) = _
    rw [eq]
    exact phase_shift M (r j) _ (u j).1 ((u j).2 i) (c.pos j) (c.θ j i)

end Dynamics.JointRotation
