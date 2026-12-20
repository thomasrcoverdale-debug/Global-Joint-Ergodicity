import Dynamics.JointModules
import Mathlib.RepresentationTheory.Basic

/-!
# The finite block condition after passage to commuting lifts

This version starts directly from independent parameter groups and their
unit-valued actions on the module. It constructs the common finite image
of the actions, and extends its quotient map by the universal property
of the profinite completion. Haar uniformity is deduced from translation
invariance. All groups here use multiplicative notation.
-/

namespace Dynamics.Joint

open MeasureTheory
noncomputable section
open scoped Classical

variable {S X R M W I J : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [Group W] [Group S] [Group X] [TopologicalSpace X]

def ExtendsFinite (embed : S → X) : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (q : S →* G),
    ∃ π : X →* G, (∀ s, π (embed s) = q s) ∧ ∀ g, IsClosed (π ⁻¹' {g})

def permMap (ρ : W →* Rˣ) (N : Reductions R M) : W →* Equiv.Perm (M ⧸ N.val) :=
  (MulAction.toPermHom Rˣ (M ⧸ N.val)).comp ρ

abbrev Img (ρ : W →* Rˣ) (N : Reductions R M) := (permMap ρ N).range

def imgMap (ρ : W →* Rˣ) (N : Reductions R M) : W →* Img ρ N :=
  (permMap ρ N).rangeRestrict

theorem image_finite (ρ : W →* Rˣ) (N : Reductions R M) : Finite (Img ρ N) := by
  letI := N.property
  infer_instance

theorem image_smul (ρ : W →* Rˣ) (N : Reductions R M) (w : W) (x : M) :
    N.val.mkQ (ρ w • x) = imgMap ρ N w • N.val.mkQ x :=
  Submodule.Quotient.mk_smul N.val (ρ w : R) x

variable {U : I → Type} [∀ i, Group (U i)]

def productMap (ρ : W →* Rˣ) (σ : ∀ i, U i →* Rˣ) (N : Reductions R M) :
    ((∀ i, U i) × W) →* ((∀ i, Img (σ i) N) × Img ρ N) where
  toFun x := (fun i => imgMap (σ i) N (x.1 i), imgMap ρ N x.2)
  map_one' := by ext <;> simp
  map_mul' := by intro x y; ext <;> simp

theorem productMap_surjective (ρ : W →* Rˣ) (σ : ∀ i, U i →* Rˣ) (N : Reductions R M) :
    Function.Surjective (productMap ρ σ N) := by
  rintro ⟨y,g⟩
  choose u hu using fun i => (permMap (σ i) N).rangeRestrict_surjective (y i)
  obtain ⟨w,hw⟩ := (permMap ρ N).rangeRestrict_surjective g
  exact ⟨(u,w),Prod.ext (funext hu) hw⟩


variable [MeasurableSpace X] [MeasurableMul X] [BorelSpace X]

theorem haar_uniform (μ : Measure X) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {G : Type} [Group G] [Fintype G] (π : X →* G) (hs : Function.Surjective π)
    (hc : ∀ g, IsClosed (π ⁻¹' {g})) : residueLaw μ π = uniform G := by
  funext z
  have heq (y : G) : residueLaw μ π y = residueLaw μ π z := by
    obtain ⟨g,hg⟩ := hs (z*y⁻¹)
    have hy : π g * y = z := by rw [hg,inv_mul_cancel_right]
    have hpre : π ⁻¹' {y} = (fun x => g * x) ⁻¹' (π ⁻¹' {z}) := by
      ext x
      simp only [Set.mem_preimage,Set.mem_singleton_iff,map_mul]
      rw [← hy,mul_right_inj]
    unfold residueLaw Measure.real
    rw [hpre,measure_preimage_mul]
  have hsum := sum_residueLaw μ π fun z => (hc z).measurableSet
  rw [Finset.sum_congr rfl (fun y _ => heq y),Finset.sum_const,Finset.card_univ,
      nsmul_eq_mul] at hsum
  exact (eq_div_iff (Nat.cast_pos.mpr Fintype.card_pos : 0 < (Fintype.card G : ℝ)).ne').mpr
    ((mul_comm _ _).trans hsum)


variable [Fintype I] [Fintype J]

/-- The marked term is isolated on one side of the equation. The finite
witness j can encode all choices of labels and all constant terms. -/
def latticeEvent (ρ : W →* Rˣ) (σ : ∀ i, U i →* Rˣ) (seed c : J → M) (z : J → I → M) :
    Set ((∀ i, U i) × W) :=
  {x | ∃ j, ρ x.2 • seed j = c j + ∑ i, σ i (x.1 i) • z j i}

/-- Theorem C in the commuting-lift setting. No system of reductions,
dimension estimate on the marked orbit or probability bound is assumed. -/
theorem lattice_closure_null [Algebra.FiniteType ℤ R] [Module.Finite R M]
    (μ : Measure X) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (embed : ((∀ i, U i) × W) → X) (extend : ExtendsFinite embed)
    (ρ : W →* Rˣ) (σ : ∀ i, U i →* Rˣ) (seed c : J → M) (z : J → I → M)
    (inf : ∀ j, (Set.range fun w => ρ w • seed j).Infinite) :
    μ (closure (embed '' latticeEvent ρ σ seed c z)) = 0 := by
  letI : MulAction W M := MulAction.compHom M ρ
  letI G (N : Reductions R M) : Fintype (Img ρ N) :=
    @Fintype.ofFinite _ (image_finite ρ N)
  letI H (N : Reductions R M) (i : I) : Fintype (Img (σ i) N) :=
    @Fintype.ofFinite _ (image_finite (σ i) N)
  letI Y (N : Reductions R M) : Fintype (∀ i, Img (σ i) N) := by
    letI := H N
    infer_instance
  have hf (N : Reductions R M) : Finite ((∀ i, Img (σ i) N) × Img ρ N) := by
    letI : Fintype ((∀ i, Img (σ i) N) × Img ρ N) := @instFintypeProd _ _ (Y N) (G N)
    exact Finite.of_fintype _
  choose π hπ hc using fun N => @extend _ _ (hf N) (productMap ρ σ N)
  have hu (N : Reductions R M) : residueLaw μ (π N) = uniform _ := by
    apply haar_uniform μ (π N) _ (hc N)
    intro y
    obtain ⟨s,rfl⟩ := productMap_surjective ρ σ N y
    exact ⟨embed s,hπ N s⟩
  let yt := fun N : Reductions R M => fun y : (∀ i, Img (σ i) N) => fun j =>
    N.val.mkQ (c j) + ∑ i, y i • N.val.mkQ (z j i)
  refine relation_closure_null μ embed Prod.snd (fun _ j => j) seed
    (fun x j => c j + ∑ i, σ i (x.1 i) • z j i) inf
    (fun N : Reductions R M => N.val.mkQ) (module_separating R M)
    (fun N => imgMap ρ N) (image_smul ρ)
    (fun N => π N) hc hu (fun _ _ j => j) yt ?_ (fun _ _ _ => rfl) ?_
  · intro N x
    dsimp only
    rw [hπ]
    rfl
  · intro N x j
    dsimp only
    rw [hπ,map_add,map_sum]
    simp only [yt,productMap,MonoidHom.coe_mk,OneHom.coe_mk,image_smul]


/-- All the data in (5) for a common action of a finitely generated
abelian group. The abelian group of labels need not be finitely generated.
The representation is the action *after* obtaining commuting lifts. -/
theorem commuting_relation_null {Γ : Type} [CommGroup Γ] [Group.FG Γ]
    (μ : Measure X) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (embed : ((∀ i, U i) × W) → X) (extend : ExtendsFinite embed)
    (A : Representation ℤ Γ M) (ρ : W →* Γ) (σ : ∀ i, U i →* Γ)
    (seed c : J → M) (z : J → I → M)
    (inf : ∀ j, (Set.range fun w => A (ρ w) (seed j)).Infinite) :
    μ (closure (embed '' {x | ∃ j, A (ρ x.2) (seed j) =
      c j + ∑ i, A (σ i (x.1 i)) (z j i)})) = 0 := by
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
  have h := lattice_closure_null μ embed extend (e.comp ρ) (fun i => e.comp (σ i)) a b d inf'
  refine measure_mono_null (closure_mono (Set.image_mono ?_)) h
  rintro x ⟨j,hj⟩
  refine ⟨j,Subtype.ext ?_⟩
  simp only [MonoidHom.comp_apply,Submodule.coe_add,Submodule.coe_sum,ev]
  exact hj

end
end Dynamics.Joint

