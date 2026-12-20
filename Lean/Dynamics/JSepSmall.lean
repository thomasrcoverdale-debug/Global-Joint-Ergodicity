import Dynamics.JointLattice

/-! Finite tests for individual cosets. Extending a test on a subgroup
to the ambient lattice uses the image of its kernel. -/

namespace Dynamics.Joint
open MeasureTheory
noncomputable section
open scoped Classical

variable {S W I J M R : Type} [Group S] [Group W] [CommRing R] [AddCommGroup M] [Module R M]
  {U : I → Type} [∀ i, Group (U i)] [Fintype I] [Fintype J]

def HasTests (s : Set S) (C : ℕ) : Prop :=
  ∀ H : ℕ, ∃ (G : Type) (_g : Group G) (_f : Fintype G) (q : S →* G) (t : Finset G),
    Function.Surjective q ∧ (∀ x ∈ s, q x ∈ t) ∧ H * t.card ≤ C * Fintype.card G

theorem HasTests.mono {s t : Set S} {C : ℕ} (h : HasTests s C) (le : t ⊆ s) :
    HasTests t C := by
  intro H
  obtain ⟨G,g,f,q,u,sur,sub,b⟩ := h H
  exact ⟨G,g,f,q,u,sur,fun x hx => sub x (le hx),b⟩

theorem lattice_tests [Algebra.FiniteType ℤ R] [Module.Finite R M]
    (ρ : W →* Rˣ) (σ : ∀ i, U i →* Rˣ) (seed c : J → M) (z : J → I → M)
    (inf : ∀ j, (Set.range fun w => ρ w • seed j).Infinite) :
    HasTests (latticeEvent ρ σ seed c z) (Fintype.card J) := by
  intro H₀
  letI : MulAction W M := MulAction.compHom M ρ
  letI G (N : Reductions R M) : Fintype (Img ρ N) :=
    @Fintype.ofFinite _ (image_finite ρ N)
  letI H (N : Reductions R M) (i : I) : Fintype (Img (σ i) N) :=
    @Fintype.ofFinite _ (image_finite (σ i) N)
  letI Y (N : Reductions R M) : Fintype (∀ i, Img (σ i) N) := by
    letI := H N
    infer_instance
  let yt := fun N : Reductions R M => fun y : (∀ i, Img (σ i) N) => fun j =>
    N.val.mkQ (c j) + ∑ i, y i • N.val.mkQ (z j i)
  obtain ⟨N,t,sub,b⟩ := relation_test_exists (S:= ((∀ i, U i) × W)) id Prod.snd (fun _ j => j) seed
    (fun x j => c j + ∑ i, σ i (x.1 i) • z j i) inf
    (fun N : Reductions R M => N.val.mkQ) (module_separating R M)
    (fun N => imgMap ρ N) (image_smul ρ)
    (fun N => productMap ρ σ N) (fun _ _ j => j) yt (fun _ _ => rfl) (fun _ _ _ => rfl) (by
      intro N x j
      dsimp only
      rw [map_add,map_sum]
      simp only [yt,productMap,MonoidHom.coe_mk,OneHom.coe_mk,image_smul,id_eq]) H₀
  · rw [Set.image_id] at sub
    exact ⟨_,_,_,productMap ρ σ N,t,productMap_surjective ρ σ N,sub,b⟩
theorem commuting_tests {Γ : Type} [CommGroup Γ] [Group.FG Γ]
    (A : Representation ℤ Γ M) (ρ : W →* Γ) (σ : ∀ i, U i →* Γ)
    (seed c : J → M) (z : J → I → M)
    (inf : ∀ j, (Set.range fun w => A (ρ w) (seed j)).Infinite) :
    HasTests {x : ((∀ i, U i) × W) | ∃ j, A (ρ x.2) (seed j) =
      c j + ∑ i, A (σ i (x.1 i)) (z j i)} (Fintype.card J) := by
  let B := MonoidAlgebra ℤ Γ
  letI : CommRing B := inferInstanceAs (CommRing (MonoidAlgebra ℤ Γ))
  letI : Algebra.FiniteType ℤ B := MonoidAlgebra.finiteType_iff_group_fg.mpr inferInstance
  letI : Module B M := Module.compHom M A.asAlgebraHom.toRingHom
  let T := (Set.range seed ∪ Set.range c) ∪ Set.range (fun p : J × I => z p.1 p.2)
  have ht : T.Finite := ((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _)
  let L := Submodule.span B T
  letI : Module.Finite B L := Module.Finite.iff_fg.mpr (Submodule.fg_span ht)
  let a : J → L := fun j => ⟨seed j,Submodule.subset_span (Or.inl (Or.inl ⟨j,rfl⟩))⟩
  let b : J → L := fun j => ⟨c j,Submodule.subset_span (Or.inl (Or.inr ⟨j,rfl⟩))⟩
  let d : J → I → L := fun j i => ⟨z j i,Submodule.subset_span (Or.inr ⟨(j,i),rfl⟩)⟩
  let e : Γ →* Bˣ := (MonoidAlgebra.of ℤ Γ).toHomUnits
  have ev (g : Γ) (x : L) : ((e g • x : L) : M) = A g x.val := by
    change A.asAlgebraHom ((MonoidAlgebra.of ℤ Γ) g) x.val = _
    rw [Representation.asAlgebraHom_of]
  have inf' (j : J) : (Set.range fun w => e (ρ w) • a j).Infinite := by
    intro hf
    apply inf j
    apply (hf.image L.subtype).subset
    rintro _ ⟨w,rfl⟩
    exact ⟨_,⟨w,rfl⟩,ev _ _⟩
  have h := lattice_tests (e.comp ρ) (fun i => e.comp (σ i)) a b d inf'
  apply h.mono
  rintro x ⟨j,hj⟩
  refine ⟨j,Subtype.ext ?_⟩
  simp only [MonoidHom.comp_apply,Submodule.coe_add,Submodule.coe_sum,ev]
  exact hj

end
end Dynamics.Joint

