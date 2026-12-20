import Dynamics.JSepRefine

namespace Dynamics.Joint
open scoped Classical
noncomputable section

theorem hasTests_iUnion {S T : Type} [Group S] [Finite T]
    (s : T → Set S) (hs : ∀ i, ∃ C, HasTests (s i) C) : ∃ C, HasTests (⋃ i, s i) C := by
  letI := Fintype.ofFinite T
  have aux (t : Finset T) : ∃ C, HasTests (⋃ i ∈ t, s i) C := by
    induction t using Finset.induction_on with
    | empty =>
      simp
      refine ⟨0,fun H => ⟨Unit,inferInstance,inferInstance,1,∅,?_,?_,?_⟩⟩
      · intro x; exact ⟨1, Subsingleton.elim _ _⟩
      · simp
      · simp
    | @insert i t hi ih =>
      obtain ⟨a,ha⟩ := hs i
      obtain ⟨b,hb⟩ := ih
      exact ⟨a+b,by simpa only [Finset.set_biUnion_insert] using ha.union hb⟩
  simpa using aux Finset.univ

theorem coset_tests {S T : Type} [CommGroup S] [CommGroup T]
    (s : Set T) (f : S →* T) (hi : Function.Injective f) (hf : f.range.FiniteIndex)
    (tests : ∀ r, ∃ C, HasTests ((fun a => r * f a) ⁻¹' s) C) :
    ∃ C, HasTests s C := by
  obtain ⟨r,hr⟩ := coset_reps f
  let u (i : T ⧸ f.range) := fun a => r i * f a
  let pieces i := u i '' (u i ⁻¹' s)
  have hsub : s ⊆ ⋃ i, pieces i := by
    intro x hx
    obtain ⟨i,y,hy⟩ := hr x
    exact Set.mem_iUnion.mpr ⟨i,y,show r i * f y ∈ s from hy.symm ▸ hx,hy⟩
  have h (i) : ∃ C, HasTests (pieces i) C := by
    obtain ⟨_,ht⟩ := tests (r i)
    exact ⟨_,ht.affine f hi hf (r i)⟩
  obtain ⟨C,hC⟩ := hasTests_iUnion pieces h
  exact ⟨C,hC.mono hsub⟩

variable {M W I Γ : Type} [AddCommGroup M] [CommGroup W] [Fintype I]
  {U : I → Type} [∀ i, CommGroup (U i)]
  [CommGroup Γ] [Group.FG Γ]
  (B : W → Set M) (C : ∀ i, U i → Set M) (F : Set M)

variable [Group.FG W] [Group.FG ((∀ i, U i) × W)] [IsMulTorsionFree ((∀ i, U i) × W)]

set_option maxHeartbeats 1600000 in
theorem block_tests
    (hb : BlockOrbit B) (bfin : ∀ w, (B w).Finite) (cfin : ∀ i u, (C i u).Finite) (ff : F.Finite)
    {D : ℕ} (pos : 0 < D)
    (A : Representation ℤ Γ M) (ρ : W →* Γ) (σ : ∀ i, U i →* Γ)
    (bact : ∀ u w, B (u * w ^ D) = (A (ρ w)) '' B u)
    (cact : ∀ i u w, C i (u * w ^ D) = (A (σ i w)) '' C i u) :
    ∃ C₀ : ℕ, HasTests (blockRelation B C F) C₀ := by
  apply coset_tests _ (powMonoidHom D) (pow_left_injective pos.ne') (powers_finite_index _ pos)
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
