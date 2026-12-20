import Dynamics.AdvanceBridge

-- Source module Dynamics.LiftTheoremBasis
section
/-! The lifting lemma for any integral lattice. Only the translations of
a basis are assumed to lift. No countability assumption on the ambient
abelian group or choice of a common ordering of each block is needed. -/
open scoped Classical
noncomputable section
namespace Dynamics.Joint.Separation
open Lifting Lifting.Rot

variable {I J M L : Type} [Fintype I] [AddCommGroup M] [AddCommGroup L]
    (β : Basis I ℤ M)

include β in
theorem lattice_fg : Group.FG (Multiplicative M) :=
  AddGroup.fg_iff_mul_fg.mp (Module.Finite.iff_addGroup_fg.mp (Module.Finite.of_basis β))

include β in
theorem lattice_tf : IsMulTorsionFree (Multiplicative M) := by
  constructor
  intro n hn x y h
  have he := congrArg Multiplicative.toAdd h
  rw [toAdd_pow,toAdd_pow] at he
  apply Multiplicative.toAdd.injective
  apply β.equivFun.injective
  have ht := congrArg β.equivFun he
  rw [map_nsmul,map_nsmul] at ht
  funext i
  have e := congrFun ht i
  simpa [nsmul_eq_mul,hn] using e

include β in
theorem lattice_sections : Sections (Multiplicative M) := by
  letI := lattice_fg β
  letI : Module.Finite ℤ M := Module.Finite.of_basis β
  letI : Module.Free ℤ M := Module.Free.of_basis β
  letI : UniqueProds (Multiplicative M) :=
    β.equivFun.toAddEquiv.toMultiplicative.uniqueProds_iff.mpr inferInstance
  intro E g t J fj T gt ft π r reg sur compact cl sep
  exact section_of_layers π (free_chart M) r reg sur compact cl sep
    (simple_layers (free_chart M) reg)

variable (F : J → Multiplicative M → Set L)
    (lift : ∀ i, ∃ e : AddAut L, Realizes F (Multiplicative.ofAdd (β i)) e)

include lift in
theorem from_basis (x : Multiplicative M) : ∃ e, Realizes F x e := by
  have basis (i) : Multiplicative.ofAdd (β i) ∈ (pr F).range := by
    obtain ⟨e,he⟩ := lift i
    exact ⟨⟨(_,e),he⟩,rfl⟩
  have hx : x ∈ (pr F).range := by
    have e : x = ∏ i, Multiplicative.ofAdd (β i) ^ (β.repr x.toAdd i) := by
      apply Multiplicative.toAdd.injective
      simp only [toAdd_prod,toAdd_zpow]
      exact (β.sum_repr x.toAdd).symm
    rw [e]
    exact (pr F).range.prod_mem fun i _ => (pr F).range.zpow_mem (basis i) _
  obtain ⟨u,hu⟩ := hx
  rw [← hu]
  exact ⟨u.val.2,u.property⟩

include lift in
theorem lattice_lifts [Fintype J] (fin : ∀ j a, (F j a).Finite) :
    ∃ (H : AddSubgroup L) (D : ℕ), 0 < D ∧ ∃ A : Representation ℤ (Multiplicative M) H,
    (∀ j a, F j a ⊆ H) ∧
    (∀ j a b, H.subtype ⁻¹' F j (a*b^D) = A b '' (H.subtype ⁻¹' F j a)) :=
  linear_lifts F (lattice_sections β) fin (from_basis β F lift)

end Dynamics.Joint.Separation
end
end

-- Source module Dynamics.LiftTheoremSplit
section
open scoped Classical
noncomputable section
namespace Dynamics.Joint.Separation

variable {J : Type} (Λ : J → Type) [∀ j, AddCommGroup (Λ j)] (i : J)

abbrev Grid := Multiplicative (∀ j, Λ j)
abbrev Factor (j : J) := Multiplicative (Λ j)
abbrev Other {J : Type} (i : J) := {j : J // j ≠ i}
abbrev Split := ((j : Other i) → Factor Λ j.val) × Factor Λ i

def axis (j : J) : Factor Λ j →* Grid Λ :=
  AddMonoidHom.toMultiplicative (LinearMap.single ℤ Λ j).toAddMonoidHom

def split : Grid Λ →* Split Λ i where
  toFun v := (fun j => Multiplicative.ofAdd (v.toAdd j.val), Multiplicative.ofAdd (v.toAdd i))
  map_one' := rfl
  map_mul' _ _ := rfl

theorem split_surj : Function.Surjective (split Λ i) := by
  intro y
  obtain ⟨x,h⟩ := (Equiv.piSplitAt i (Factor Λ)).surjective (y.2,y.1)
  exact ⟨Multiplicative.ofAdd (fun j => (x j).toAdd),
    Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)⟩

theorem split_inj : Function.Injective (split Λ i) := by
  intro a b h
  apply Multiplicative.toAdd.injective
  funext j
  by_cases hj : j = i
  · subst j; exact congrArg (fun z : Split Λ i => z.2.toAdd) h
  · exact congrArg (fun z : Split Λ i => (z.1 ⟨j,hj⟩).toAdd) h

theorem split_tf [IsMulTorsionFree (Grid Λ)] : IsMulTorsionFree (Split Λ i) := by
  constructor
  intro n hn x y h
  obtain ⟨a,rfl⟩ := split_surj Λ i x
  obtain ⟨b,rfl⟩ := split_surj Λ i y
  dsimp only at h
  rw [← map_pow,← map_pow] at h
  exact congrArg _ (pow_left_injective hn (split_inj Λ i h))

theorem factor_fg [Group.FG (Split Λ i)] : Group.FG (Factor Λ i) :=
  Group.fg_of_surjective (f := MonoidHom.snd ((j : Other i) → Factor Λ j.val) (Factor Λ i)) (fun y => ⟨(1,y),rfl⟩)

variable {B L : Type} [AddCommGroup L] [AddAction (∀ j, Λ j) B]
    (blocks : B → Set L) (init : J → B)

def orbit (j : J) (a : Grid Λ) := blocks (a.toAdd +ᵥ init j)

def visited (j : J) (x : Factor Λ j) := orbit Λ blocks init j (axis Λ j x)

theorem marked (H : AddSubgroup L)
    (sp : ∀ b b', b ≠ b' → Disjoint (blocks b) (blocks b'))
    (ne : ∀ b, (blocks b).Nonempty)
    (sub : ∀ j v, visited Λ blocks init j v ⊆ H)
    (inf : (Set.range fun v : Λ i => Pi.single i v +ᵥ init i).Infinite) :
    BlockOrbit (fun v => H.subtype ⁻¹' visited Λ blocks init i v) := by
  let p (x : Factor Λ i) := (axis Λ i x).toAdd +ᵥ init i
  have detect (a b : B) (ha : blocks a ⊆ H)
      (eq : H.subtype ⁻¹' blocks a = H.subtype ⁻¹' blocks b) : a = b := by
    obtain ⟨x,hx⟩ := ne a
    have hy : (⟨x,ha hx⟩ : H) ∈ H.subtype ⁻¹' blocks b := eq ▸
      (show (⟨x,ha hx⟩ : H) ∈ H.subtype ⁻¹' blocks a from hx)
    by_contra h
    exact Set.disjoint_left.mp (sp _ _ h) hx (show x ∈ blocks b from hy)
  refine ⟨?_,?_,?_⟩
  · intro u v x hu hv
    have e : p u = p v := by
      by_contra h
      exact Set.disjoint_left.mp (sp _ _ h) (show x.val ∈ blocks (p u) from hu)
        (show x.val ∈ blocks (p v) from hv)
    exact congrArg (fun b => H.subtype ⁻¹' blocks b) e
  · intro t u v eq
    have e : p u = p v := detect _ _ (sub i u) eq
    unfold p at e
    simp only [visited,orbit,map_mul,toAdd_mul,add_vadd,e]
  · intro fin
    apply inf
    let r (b : B) := H.subtype ⁻¹' blocks b
    have hf : (r '' Set.range fun v : Λ i => Pi.single i v +ᵥ init i).Finite := by
      refine fin.subset ?_
      rintro _ ⟨_,⟨v,rfl⟩,rfl⟩
      exact ⟨Multiplicative.ofAdd v,rfl⟩
    apply hf.of_finite_image
    rintro _ ⟨v,rfl⟩ b _ e
    exact detect _ b (sub i (Multiplicative.ofAdd v)) e

end Dynamics.Joint.Separation
end
end

-- Source module Dynamics.LiftTheoremC
section
/-! # Theorem C. Finite-quotient separation
The finite direct sum of arbitrary abelian summands is given a finite
integral basis. The parameter group uses multiplicative notation in the
completion. The block action and label group use additive notation.
No commutation of the inducing automorphisms is imposed. -/

open scoped Classical
noncomputable section
namespace Dynamics.Joint.Separation

variable {J I L B : Type} [Fintype J] [Fintype I] [AddCommGroup L]
    (Λ : J → Type) [∀ j, AddCommGroup (Λ j)] [AddAction (∀ j, Λ j) B]
    (blocks : B → Set L) (init : J → B) (F : Set L)

/-- Equation (4), with one summand from each moving block. -/
def relation : Set (Grid Λ) :=
  {v | ∃ z ∈ F, ∃ a : J → L,
    (∀ j, a j ∈ blocks (Pi.single j (v.toAdd j) +ᵥ init j)) ∧ z + ∑ j, a j = 0}

variable (β : Basis I ℤ (∀ j, Λ j)) (i : J)
    (fin : ∀ b, (blocks b).Finite)
    (ne : ∀ b, (blocks b).Nonempty)
    (sp : ∀ b b', b ≠ b' → Disjoint (blocks b) (blocks b'))
    (ff : F.Finite)
    (lift : ∀ k, ∃ e : L ≃+ L, ∀ b, e '' blocks b = blocks (β k +ᵥ b))
    (inf : (Set.range fun v : Λ i => Pi.single i v +ᵥ init i).Infinite)

include lift in
omit [Fintype J] [Fintype I] in
theorem basis_action (k : I) :
    ∃ e, Lifting.Rot.Realizes (orbit Λ blocks init) (Multiplicative.ofAdd (β k)) e := by
  obtain ⟨e,he⟩ := lift k
  refine ⟨e,?_⟩
  intro j b x
  change x ∈ blocks (b.toAdd +ᵥ init j) ↔ e x ∈ blocks ((β k + b.toAdd) +ᵥ init j)
  rw [add_vadd,← he]
  constructor
  · exact fun hx => ⟨_,hx,rfl⟩
  · rintro ⟨y,hy,eq⟩
    exact e.injective eq ▸ hy

include fin ne sp ff lift inf

set_option maxHeartbeats 1200000 in
theorem relation_tests : ∃ C, HasTests (relation Λ blocks init F) C := by
  obtain ⟨H,D,pos,A,sub,act⟩ := lattice_lifts β (orbit Λ blocks init)
    (basis_action Λ blocks init β lift) (fun j v => fin _)
  letI : Group.FG (Grid Λ) := lattice_fg β
  letI : IsMulTorsionFree (Grid Λ) := lattice_tf β
  letI : Group.FG (Split Λ i) := Group.fg_of_surjective (split_surj Λ i)
  letI := split_tf Λ i
  letI := factor_fg Λ i
  let W (j : J) (v : Factor Λ j) := H.subtype ⁻¹' visited Λ blocks init j v
  have bs (j : J) (v : Factor Λ j) : visited Λ blocks init j v ⊆ H := sub j _
  have ba (j : J) (u v : Factor Λ j) : W j (u*v^D) = A (axis Λ j v) '' W j u := by
    unfold W visited
    rw [map_mul,map_pow]
    exact act _ _ _
  have bf (j : J) (v : Factor Λ j) : (W j v).Finite :=
    (fin _).preimage (AddSubgroup.subtype_injective H).injOn
  have hf : (H.subtype ⁻¹' F).Finite :=
    ff.preimage (AddSubgroup.subtype_injective H).injOn
  obtain ⟨C,hC⟩ := block_tests (W i) (fun j : Other i => W j.val)
    (H.subtype ⁻¹' F) (marked Λ i blocks init H sp ne bs inf) (bf i) (fun _ => bf _) hf
    pos A (axis Λ i) (fun j => axis Λ j.val) (ba i) (fun j => ba j.val)
  refine ⟨C,(JointRotation.preimage_tests (split Λ i) (split_surj Λ i) hC).mono ?_⟩
  rintro v ⟨a,ha,y,hy,h⟩
  have ym (j : J) : y j ∈ H := bs j (Multiplicative.ofAdd (v.toAdd j)) (hy j)
  have am : a ∈ H := by
    rw [eq_neg_iff_add_eq_zero.mpr h]
    exact H.neg_mem (H.sum_mem (fun j _ => ym j))
  refine ⟨⟨y i,ym i⟩,hy i,⟨a,am⟩,ha,
      fun j => ⟨y j.val,ym j.val⟩,(fun j => hy j.val),?_⟩
  apply H.subtype_injective
  rw [map_add,map_add,map_sum,map_zero]
  change y i + (a + ∑ j : Other i, y j.val) = 0
  rw [add_left_comm,← Finset.sum_subtype (Finset.univ.erase i)
      (show ∀ j, j ∈ Finset.univ.erase i ↔ j ≠ i by simp) y,
      Finset.add_sum_erase _ _ (Finset.mem_univ _)]
  exact h

/-- Theorem C, for a basis of the whole finite direct sum. -/
theorem theorem_C :
    hatHaar (Grid Λ) (closure (intoHat (Grid Λ) '' relation Λ blocks init F)) = 0 := by
  obtain ⟨C,hC⟩ := relation_tests Λ blocks init F β i fin ne sp ff lift inf
  exact hC.null

end Dynamics.Joint.Separation
end
end

-- Source module Dynamics.LiftTheoremTest
section
/-! A single integer modulus works for every probability law at a fixed
requested precision. The modulus is existential, with no asserted rate. -/
open MeasureTheory
open scoped Classical
noncomputable section
namespace Dynamics.Joint.Separation

abbrev Modulus := {n : ℕ // 0 < n}
def Mod (S : Type) [CommGroup S] (Q : Modulus) :=
  S ⧸ (powMonoidHom (α := S) Q.val).range

instance (S : Type) [CommGroup S] (Q : Modulus) : CommGroup (Mod S Q) :=
  inferInstanceAs (CommGroup (S ⧸ (powMonoidHom (α := S) Q.val).range))

instance (S : Type) [CommGroup S] [Group.FG S] (Q : Modulus) : Fintype (Mod S Q) := by
  letI := powers_finite_index S Q.property
  exact Fintype.ofFinite (S ⧸ (powMonoidHom (α := S) Q.val).range)

def reduce (S : Type) [CommGroup S] (Q : Modulus) : S →* Mod S Q :=
  QuotientGroup.mk' (powMonoidHom (α := S) Q.val).range

variable {S : Type} [CommGroup S] {s : Set S} {C K : ℕ}

theorem rescale_test (tests : HasTests s C) (hK : 0 < K ∨ s = ∅) : HasTests s K := by
  intro H
  obtain ⟨G,g,f,p,t,sur,sub,b⟩ := tests ((C+1)*H)
  rcases hK with hK|rfl
  · refine ⟨G,g,f,p,t,sur,sub,?_⟩
    have one : H * t.card ≤ Fintype.card G := by
      apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos C)
      rw [← mul_assoc]
      exact b.trans (Nat.mul_le_mul_right _ (Nat.le_succ C))
    exact one.trans (Nat.le_mul_of_pos_left _ hK)
  · exact ⟨G,g,f,p,∅,sur,by simp,by simp⟩

theorem power_test [Group.FG S] (tests : HasTests s K) (H : ℕ) :
    ∃ (Q : Modulus) (u : Finset (Mod S Q)), (∀ x ∈ s, reduce S Q x ∈ u) ∧
      H * u.card ≤ K * Fintype.card (Mod S Q) := by
  obtain ⟨G,g,f,p,t,sur,sub,b⟩ := tests H
  let Q : Modulus := ⟨Fintype.card G,Fintype.card_pos⟩
  let N := (powMonoidHom (α := S) Q.val).range
  have le : N ≤ p.ker := by
    rintro _ ⟨x,rfl⟩
    rw [MonoidHom.mem_ker,powMonoidHom_apply,map_pow]
    exact pow_card_eq_one
  let a : Mod S Q →* G := QuotientGroup.lift N p le
  have eq (x : S) : a (reduce S Q x) = p x := rfl
  have onto : Function.Surjective a := by
    intro y
    obtain ⟨x,rfl⟩ := sur y
    exact ⟨_,eq x⟩
  obtain ⟨u,cover,bound⟩ := refine_card a onto t b
  exact ⟨Q,u,fun x hx => cover _ (sub x hx),bound⟩

variable {J I L B : Type} [Fintype J] [Fintype I] [AddCommGroup L]
    (Λ : J → Type) [∀ j, AddCommGroup (Λ j)] [AddAction (∀ j, Λ j) B]
    (blocks : B → Set L) (init : J → B) (F : Set L)
    (β : Basis I ℤ (∀ j, Λ j)) (i : J)
    (fin : ∀ b, (blocks b).Finite)
    (ne : ∀ b, (blocks b).Nonempty)
    (sp : ∀ b b', b ≠ b' → Disjoint (blocks b) (blocks b'))
    (ff : F.Finite)
    (lift : ∀ k, ∃ e : L ≃+ L, ∀ b, e '' blocks b = blocks (β k +ᵥ b))
    (inf : (Set.range fun v : Λ i => Pi.single i v +ᵥ init i).Infinite)

include fin ne sp ff lift inf

/-- The finite-test inequality after Theorem C. -/
theorem finite_test {H : ℕ} (hH : 0 < H) :
    letI : Group.FG (Grid Λ) := lattice_fg β
    ∃ Q : Modulus, ∀ [MeasurableSpace (Grid Λ)] [MeasurableSingletonClass (Grid Λ)]
        (ρ : Measure (Grid Λ)) [IsProbabilityMeasure ρ],
      ρ.real (relation Λ blocks init F) ≤
        ((F.ncard * ∏ j, (blocks (init j)).ncard : ℕ) : ℝ) / H +
        totalVariation (residueLaw ρ (reduce (Grid Λ) Q)) (uniform (Mod (Grid Λ) Q)) := by
  letI : Group.FG (Grid Λ) := lattice_fg β
  letI : Countable (Grid Λ) := (β.equivFun.injective.comp Multiplicative.toAdd.injective).countable
  obtain ⟨C,hC⟩ := relation_tests Λ blocks init F β i fin ne sp ff lift inf
  have hk : 0 < F.ncard * ∏ j, (blocks (init j)).ncard ∨ relation Λ blocks init F = ∅ := by
    rcases F.eq_empty_or_nonempty with h|h
    · right; simp [h,relation]
    · exact Or.inl (Nat.mul_pos ((Set.ncard_pos ff).mpr h)
        (Finset.prod_pos (fun j _ => (Set.ncard_pos (fin _)).mpr (ne _))))
  obtain ⟨Q,u,sub,b⟩ := power_test (rescale_test hC hk) H
  refine ⟨Q,?_⟩
  intro m ms ρ hp
  exact (measure_le_residue_mass ρ _ _ u sub).trans
    (mass_le_of_card_bound _ (sum_residueLaw ρ _ (fun _ => (Set.to_countable _).measurableSet))
      u hH b)

end Dynamics.Joint.Separation
end
end
