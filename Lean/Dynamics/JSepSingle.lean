import Dynamics.JSepBridge

open scoped Classical
noncomputable section
namespace Dynamics.JointRotation
open Dynamics.Joint.Strip
variable {J : Type} [Fintype J] (N : Names J)
    (g : ∀ j, Joint.Strip.Lattice (N.coords.I j) →+ N.P)

/- If the blocks are singletons the permutation cocycle disappears
on the subgroup they generate, regardless of the ambient lifts. -/
set_option maxHeartbeats 1400000 in
theorem singleton_lift (sp : ∀ b, (N.blocks b).Subsingleton)
    (h : ∀ v, Lifts N.blocks (combine g v)) : PowerLift N g := by
  let H := AddSubgroup.closure (⋃ b, N.blocks b)
  have sub (b : N.B) : N.blocks b ⊆ H :=
    fun _ hx => AddSubgroup.subset_closure (Set.mem_iUnion.mpr ⟨b,hx⟩)
  choose e he using h
  let P := fun v : Grid N.coords => combine g v.toAdd
  let a := fun v : Grid N.coords => e v.toAdd
  have mem (v : Grid N.coords) (b : N.B) {x} (hx : x ∈ N.blocks b) :
      a v x ∈ N.blocks (P v +ᵥ b) := by
    unfold P
    rw [← he]
    exact ⟨_,hx,rfl⟩
  have closed (v : Grid N.coords) {x} (hx : x ∈ H) : a v x ∈ H := by
    refine AddSubgroup.closure_induction (p:=fun x _ => a v x ∈ H) ?_ ?_ ?_ ?_ hx
    · intro x hm
      obtain ⟨b,hb⟩ := Set.mem_iUnion.mp hm
      exact sub _ (mem v b hb)
    · simp only [map_zero]; exact H.zero_mem
    · intro x y _ _ h₁ h₂; rw [map_add]; exact H.add_mem h₁ h₂
    · intro x _ h₁; rw [map_neg]; exact H.neg_mem h₁
  let T (v : Grid N.coords) : H →+ H :=
    { toFun := fun x => ⟨a v x.val,closed v x.property⟩
      map_zero' := Subtype.ext (map_zero (a v))
      map_add' := fun x y => Subtype.ext (map_add (a v) x.val y.val) }
  have mul (u v : Grid N.coords) {x} (hx : x ∈ H) : a (u*v) x = a u (a v x) := by
    refine AddSubgroup.closure_induction (p:=fun x _ => a (u*v) x = a u (a v x)) ?_ ?_ ?_ ?_ hx
    · intro x hm
      obtain ⟨b,hb⟩ := Set.mem_iUnion.mp hm
      apply sp _ (mem (u*v) b hb)
      simp only [P,toAdd_mul,map_add,add_vadd]
      exact mem u _ (mem v b hb)
    · simp
    · intro x y _ _ h₁ h₂; simp only [map_add,h₁,h₂]
    · intro x _ h₁; simp only [map_neg,h₁]
  let A : Representation ℤ (Grid N.coords) H :=
    { toFun := fun v => (T v).toIntLinearMap
      map_one' := by
        apply LinearMap.ext
        intro x
        apply Subtype.ext
        apply (a 1).injective
        exact (show a (1:Grid N.coords) (a 1 x.val) = a 1 x.val by
          rw [← mul 1 1 x.property,one_mul])
      map_mul' := fun u v => LinearMap.ext fun x => Subtype.ext (mul u v x.property) }
  refine ⟨H,1,Nat.one_pos,A,fun _ _ => sub _,?_⟩
  intro j u v
  have e' : chosen N g j (u * v ^ 1) = a (axis N j v) '' chosen N g j u := by
    unfold chosen a
    rw [he]
    change _ = N.blocks (combine g (Pi.single j v.toAdd) +ᵥ _)
    rw [combine_single,pow_one,toAdd_mul,map_add,add_comm,add_vadd]
  rw [e']
  ext x
  constructor
  · rintro ⟨y,hy,hy'⟩
    exact ⟨⟨y,sub _ hy⟩,hy,Subtype.ext hy'⟩
  · rintro ⟨y,hy,rfl⟩
    exact ⟨y.val,hy,rfl⟩


theorem singleton_grid_tests (sp : ∀ b, (N.blocks b).Subsingleton)
    (h : ∀ v, Lifts N.blocks (combine g v))
    (hi : (Set.range fun v => combine g (Pi.single N.i v) +ᵥ N.init N.i).Infinite) :
    ∃ C, Joint.HasTests {v : Grid N.coords | Relates N.blocks N.anchor N.init
        (fun j => g j) v.toAdd} C :=
  grid_tests_of_power N g (singleton_lift N g sp h) hi

end Dynamics.JointRotation
