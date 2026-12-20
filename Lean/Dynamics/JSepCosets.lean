import Dynamics.JSepImage

namespace Dynamics.Joint
open MeasureTheory
open scoped Classical
noncomputable section

variable {S T W : Type} [CommGroup S] [CommGroup T] [CommGroup W]

theorem coset_reps (f : S →* T) :
    ∃ r : T ⧸ f.range → T, ∀ x : T, ∃ i y, r i * f y = x := by
  choose r hr using QuotientGroup.mk'_surjective f.range
  refine ⟨r,fun x => ?_⟩
  have h : (r (↑x))⁻¹ * x ∈ f.range := QuotientGroup.eq.mp (hr (↑x))
  obtain ⟨y,hy⟩ := h
  exact ⟨↑x,y,by rw [hy,mul_inv_cancel_left]⟩

/-- A finite-index rescaling of independent parameters preserves null
closure when each residue class admits arbitrarily fine finite tests. -/
theorem coset_null (s : Set T) (f : S →* T) (hi : Function.Injective f) (hf : f.range.FiniteIndex)
    (tests : ∀ r, ∃ C, HasTests ((fun a => r * f a) ⁻¹' s) C) :
    hatHaar T (closure (intoHat T '' s)) = 0 := by
  obtain ⟨r,hr⟩ := coset_reps f
  let u (i : T ⧸ f.range) := fun a => r i * f a
  let pieces i := u i '' (u i ⁻¹' s)
  have hsub : s ⊆ ⋃ i, pieces i := by
    intro x hx
    obtain ⟨i,y,hy⟩ := hr x
    exact Set.mem_iUnion.mpr ⟨i,y,show r i * f y ∈ s from hy.symm ▸ hx,hy⟩
  refine measure_mono_null (closure_mono (Set.image_mono hsub)) ?_
  rw [Set.image_iUnion, closure_iUnion_of_finite]
  apply measure_iUnion_null
  intro i
  obtain ⟨_,ht⟩ := tests (r i)
  exact (ht.affine f hi hf (r i)).null

variable {M : Type} (B : W → Set M)

/-- Coincident blocks stay coincident after translation. This is the only
use of the original permutation action on the orbit of the marked block. -/
def BlockOrbit : Prop :=
  (∀ u v x, x ∈ B u → x ∈ B v → B u = B v) ∧
  (∀ t u v, B u = B v → B (t * u) = B (t * v)) ∧
  (Set.range B).Infinite

theorem BlockOrbit.infinite_rescaled (h : BlockOrbit B)
    (f : W →* W) (hf : f.range.FiniteIndex) (a : W) :
    (Set.range fun w => B (a * f w)).Infinite := by
  intro fin
  apply h.2.2
  let F := fun (t : W) (s : Set M) => ⋃ i : {v : W // B v = s}, B (t * i.val)
  have heq (t v : W) : F t (B v) = B (t * v) := by
    refine Set.Subset.antisymm (Set.iUnion_subset fun i => ?_) ?_
    · exact (h.2.1 t i.val v i.property).le
    · exact Set.subset_iUnion (fun i : {u : W // B u = B v} => B (t * i.val)) ⟨v,rfl⟩
  obtain ⟨r,hr⟩ := coset_reps f
  refine (Set.finite_iUnion (fun i => fin.image (F (r i)))).subset ?_
  rintro _ ⟨x,rfl⟩
  obtain ⟨i,y,hy⟩ := hr (x * a⁻¹)
  refine Set.mem_iUnion.mpr ⟨i,_,⟨y,rfl⟩,?_⟩
  dsimp only
  rw [heq,mul_comm a,← mul_assoc,hy,inv_mul_cancel_right]

theorem BlockOrbit.infinite_member (h : BlockOrbit B)
    (f : W →* W) (hf : f.range.FiniteIndex) (a : W) (v : W → M)
    (hv : ∀ w, v w ∈ B (a * f w)) : (Set.range v).Infinite := by
  intro fin
  apply h.infinite_rescaled B f hf a
  let label (x : M) := ⋃ i : {u : W // x ∈ B u}, B i.val
  refine (fin.image label).subset ?_
  rintro _ ⟨w,rfl⟩
  refine ⟨v w,⟨w,rfl⟩,Set.Subset.antisymm (Set.iUnion_subset fun i => ?_) ?_⟩
  · exact (h.1 i.val (a * f w) _ i.property (hv w)).le
  · exact Set.subset_iUnion (fun i : {u : W // v w ∈ B u} => B i.val) ⟨_,hv w⟩

end
end Dynamics.Joint
