import Dynamics.JSepSmall
import Dynamics.JSepCompletion

namespace Dynamics.Joint
open MeasureTheory
open scoped Classical
noncomputable section

variable {S T : Type} [CommGroup S] [CommGroup T] {C : ℕ} {s : Set S}

theorem HasTests.affine (hs : HasTests s C)
    (f : S →* T) (hi : Function.Injective f) (hf : f.range.FiniteIndex) (r : T) :
    HasTests ((fun a => r * f a) '' s) C := by
  intro H
  obtain ⟨G,g,i,q,t,sur,sub,b⟩ := hs H
  let N := q.ker.map f
  have heq : N.index = Fintype.card G * f.range.index := by
    rw [show N = _ from rfl,Subgroup.index_map_of_injective _ hi,Subgroup.index_ker,
      q.range_eq_top_of_surjective sur,Nat.card_congr (Subgroup.topEquiv (G:=G)).toEquiv,
      Nat.card_eq_fintype_card]
  haveI : N.FiniteIndex := ⟨heq.symm ▸ Nat.mul_ne_zero Fintype.card_ne_zero hf.index_ne_zero⟩
  letI := Fintype.ofFinite (T ⧸ N)
  let p := QuotientGroup.mk' N
  choose a ha using sur
  refine ⟨T ⧸ N,inferInstance,inferInstance,p,t.image (fun x => p (r * f (a x))),QuotientGroup.mk'_surjective N,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    refine Finset.mem_image.mpr ⟨q x,sub x hx,?_⟩
    change (↑(r * f (a (q x))) : T ⧸ N) = ↑(r * f x)
    rw [QuotientGroup.eq,mul_inv_rev, mul_assoc,inv_mul_cancel_left]
    exact ⟨_,MonoidHom.mem_ker.mpr (show q ((a (q x))⁻¹ * x) = 1 by simp [ha]),by simp⟩
  · have hcard : Fintype.card G ≤ Fintype.card (T ⧸ N) := by
      rw [← Nat.card_eq_fintype_card (α := T ⧸ N),← Subgroup.index_eq_card,heq]
      exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hf.index_ne_zero)
    exact (Nat.mul_le_mul_left H Finset.card_image_le).trans (b.trans (Nat.mul_le_mul_left C hcard))

theorem HasTests.null (hs : HasTests s C) :
    hatHaar S (closure (intoHat S '' s)) = 0 := by
  let μ := hatHaar S
  let E := intoHat S '' s
  have hb (H : ℕ) (hH : 0 < H) : μ.real (closure E) ≤ (C : ℝ) / H := by
    obtain ⟨G,g,i,q,t,sur,sub,b⟩ := hs H
    obtain ⟨π,hπ,hc⟩ := intoHat_extends S G q
    have hp : Function.Surjective π := by
      intro y
      obtain ⟨x,rfl⟩ := sur y
      exact ⟨_,hπ x⟩
    have hbound := closure_le_residue_mass μ π hc E t (by
      rintro _ ⟨x,hx,rfl⟩
      rw [hπ]
      exact sub x hx)
    rw [haar_uniform μ π hp hc,mass_uniform] at hbound
    refine hbound.trans ?_
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr hH),mul_comm]
    exact_mod_cast b
  apply (measureReal_eq_zero_iff (measure_ne_top μ _)).mp
  refine le_antisymm ?_ measureReal_nonneg
  by_contra! hpos
  obtain ⟨H,hH⟩ := exists_nat_gt ((C : ℝ) / μ.real (closure E))
  have hp : (0 : ℝ) < H := (div_nonneg (Nat.cast_nonneg _) hpos.le).trans_lt hH
  have hlt := (div_lt_iff₀ hpos).mp hH
  rw [mul_comm] at hlt
  exact (not_lt_of_ge (hb H (Nat.cast_pos.mp hp))) ((div_lt_iff₀ hp).mpr hlt)
end
end Dynamics.Joint
