import Dynamics.JSepCosets
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.Algebra.Group.Torsion

/-! Theorem C in multiplicative notation for parameter lattices.
The induced action only needs to be a representation on the rescaled
sublattice. Families of finite sets are allowed at every slot, without
choosing equivariant orderings of their elements. -/

namespace Dynamics.Joint
open MeasureTheory
open scoped Classical
noncomputable section

theorem powers_finite_index (S : Type) [CommGroup S] [Group.FG S]
    {D : ℕ} (pos : 0 < D) : (powMonoidHom (α := S) D).range.FiniteIndex := by
  let N := (powMonoidHom (α := S) D).range
  haveI : Finite (S ⧸ N) := by
    apply CommGroup.finite_of_fg_torsion
    intro x
    obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective N x
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨D,pos,?_⟩
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff (N := N) (y ^ D)).mpr ⟨y,rfl⟩
  exact Subgroup.finiteIndex_of_finite_quotient (H:=N)

variable {M W I Γ : Type} [AddCommGroup M] [CommGroup W] [Fintype I]
  {U : I → Type} [∀ i, CommGroup (U i)]
  [CommGroup Γ] [Group.FG Γ]
  (B : W → Set M) (C : ∀ i, U i → Set M) (F : Set M)

/-- Slot W is marked. The other slots have indices i : I. -/
def blockRelation : Set ((∀ i, U i) × W) :=
  {x | ∃ b ∈ B x.2, ∃ c ∈ F, ∃ z : I → M, (∀ i, z i ∈ C i (x.1 i)) ∧ b + (c + ∑ i, z i) = 0}

variable [Group.FG W] [Group.FG ((∀ i, U i) × W)] [IsMulTorsionFree ((∀ i, U i) × W)]

set_option maxHeartbeats 1600000 in
/-- Theorem C after the conclusion of Appendix B, Lemma B.1. No extension
property, finite quotient, or uniformity of the completion is assumed. -/
theorem block_null
    (hb : BlockOrbit B) (bfin : ∀ w, (B w).Finite) (cfin : ∀ i u, (C i u).Finite) (ff : F.Finite)
    {D : ℕ} (pos : 0 < D)
    (A : Representation ℤ Γ M) (ρ : W →* Γ) (σ : ∀ i, U i →* Γ)
    (bact : ∀ u w, B (u * w ^ D) = (A (ρ w)) '' B u)
    (cact : ∀ i u w, C i (u * w ^ D) = (A (σ i w)) '' C i u) :
    hatHaar _ (closure (intoHat _ '' blockRelation B C F)) = 0 := by
  apply coset_null _ (powMonoidHom D) (pow_left_injective pos.ne') (powers_finite_index _ pos)
  intro r
  letI := ff.fintype
  letI := (bfin r.2).fintype
  letI : ∀ i, Fintype (C i (r.1 i)) := fun i => (cfin i (r.1 i)).fintype
  let J := F × B r.2 × ((i : I) → C i (r.1 i))
  letI : Fintype J := by unfold J; infer_instance
  let seed : J → M := fun j => j.2.1.val
  let c : J → M := fun j => -j.1.val
  let z : J → I → M := fun j i => -(j.2.2 i).val
  have inf (j : J) : (Set.range fun w => A (ρ w) (seed j)).Infinite := by
    apply hb.infinite_member B (powMonoidHom D) (powers_finite_index _ pos) r.2
    intro w
    rw [powMonoidHom_apply,bact]
    exact ⟨_,j.2.1.property,rfl⟩
  refine ⟨_,(commuting_tests A ρ σ seed c z inf).mono ?_⟩
  rintro x ⟨b,hb',a,ha,y,hy,h⟩
  change b ∈ B (r.2 * x.2 ^ D) at hb'
  rw [bact] at hb'
  obtain ⟨e,he,rfl⟩ := hb'
  have hy' (i : I) : ∃ u ∈ C i (r.1 i), A (σ i (x.1 i)) u = y i := by
    rw [← Set.mem_image,← cact]
    exact hy i
  choose t ht ht' using hy'
  let j : J := (⟨a,ha⟩,⟨e,he⟩,fun i => ⟨t i,ht i⟩)
  refine ⟨j,?_⟩
  change A (ρ x.2) e = -a + ∑ i, A (σ i (x.1 i)) (-t i)
  rw [← eq_neg_iff_add_eq_zero] at h
  simp only [map_neg,ht',Finset.sum_neg_distrib,h,neg_add]

end
end Dynamics.Joint
