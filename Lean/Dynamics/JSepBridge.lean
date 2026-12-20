import Dynamics.JBoxes
import Dynamics.JSepUnion
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation
open Dynamics.Joint.Strip
variable {J : Type} [Fintype J] (N : Names J)
abbrev CG (j : J) := Multiplicative (Joint.Strip.Lattice (N.coords.I j))
abbrev Rest := {j : J // j ≠ N.i}
abbrev Split := ((i : Rest N) → CG N i.val) × CG N N.i

def splitGrid : Grid N.coords →* Split N where
  toFun v := (fun i => Multiplicative.ofAdd (v.toAdd i.val), Multiplicative.ofAdd (v.toAdd N.i))
  map_one' := rfl
  map_mul' _ _ := rfl

omit [Fintype J] in
theorem split_surj : Function.Surjective (splitGrid N) := by
  intro y
  obtain ⟨x,h⟩ := (Equiv.piSplitAt N.i (CG N)).surjective (y.2,y.1)
  refine ⟨Multiplicative.ofAdd (fun j => (x j).toAdd),?_⟩
  exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)

theorem grid_fg : Group.FG (Grid N.coords) := by
  apply AddGroup.fg_iff_mul_fg.mp
  apply Module.Finite.iff_addGroup_fg.mp
  infer_instance

omit [Fintype J] in
theorem coord_fg (j : J) : Group.FG (CG N j) := by
  apply AddGroup.fg_iff_mul_fg.mp
  apply Module.Finite.iff_addGroup_fg.mp
  infer_instance

omit [Fintype J] in
theorem coord_inj (j : J) {n : ℕ} (hn : n ≠ 0) (x y : CG N j) (h : x ^ n = y ^ n) : x = y := by
  have he := congrArg Multiplicative.toAdd h
  rw [toAdd_pow,toAdd_pow] at he
  have h' (a b : ℤ) (ha : n • a = n • b) : a = b := by
    simpa [nsmul_eq_mul,hn] using ha
  apply Multiplicative.toAdd.injective
  refine Prod.ext (h' _ _ (congrArg Prod.fst he)) ?_
  funext i
  exact h' _ _ (congrArg (fun p => p.2 i) he)

omit [Fintype J] in
theorem split_tf : IsMulTorsionFree (Split N) := by
  constructor
  intro n hn x y he
  refine Prod.ext ?_ (coord_inj N N.i hn _ _ (congrArg Prod.snd he))
  funext j
  exact coord_inj N j.val hn _ _ (congrArg (fun p => p.1 j) he)

def axis (j : J) : CG N j →* Grid N.coords :=
  AddMonoidHom.toMultiplicative (LinearMap.single ℤ (fun k => Joint.Strip.Lattice (N.coords.I k)) j).toAddMonoidHom

variable (g : ∀ j, Joint.Strip.Lattice (N.coords.I j) →+ N.P)

def chosen (j : J) (v : CG N j) := N.blocks (g j v.toAdd +ᵥ N.init j)

/-- A simultaneous action on a subgroup containing every relevant block.
We do not require the lifts to act on the rest of the labels. -/
def PowerLift : Prop :=
  ∃ (H : AddSubgroup N.L) (D : ℕ), 0 < D ∧ ∃ A : Representation ℤ (Grid N.coords) H,
  (∀ j v, chosen N g j v ⊆ H) ∧
  (∀ j u v, H.subtype ⁻¹' chosen N g j (u * v ^ D) =
    A (axis N j v) '' (H.subtype ⁻¹' chosen N g j u))

omit [Fintype J] in
theorem detect_name (H : AddSubgroup N.L) {a b : N.B}
    (ha : N.blocks a ⊆ H)
    (eq : H.subtype ⁻¹' N.blocks a = H.subtype ⁻¹' N.blocks b) : a = b := by
  obtain ⟨x,hx⟩ := N.nonempty a
  have hy : (⟨x,ha hx⟩ : H) ∈ H.subtype ⁻¹' N.blocks b := eq ▸
    (show (⟨x,ha hx⟩ : H) ∈ H.subtype ⁻¹' N.blocks a from hx)
  by_contra h
  exact Set.disjoint_left.mp (N.disjoint _ _ h) hx (show x ∈ N.blocks b from hy)

theorem marked_orbit (H : AddSubgroup N.L)
    (sub : ∀ j v, chosen N g j v ⊆ H)
    (hi : (Set.range fun v => combine g (Pi.single N.i v) +ᵥ N.init N.i).Infinite) :
    Joint.BlockOrbit (fun v => H.subtype ⁻¹' chosen N g N.i v) := by
  refine ⟨?_,?_,?_⟩
  · intro u v x hu hv
    have e : g N.i u.toAdd +ᵥ N.init N.i = g N.i v.toAdd +ᵥ N.init N.i := by
      by_contra h
      exact Set.disjoint_left.mp (N.disjoint _ _ h) (show x.val ∈ chosen N g N.i u from hu) (show x.val ∈ chosen N g N.i v from hv)
    dsimp only [chosen]
    rw [e]
  · intro t u v huv
    have e := detect_name N H (sub N.i u) huv
    simp only [chosen,toAdd_mul,map_add,add_vadd, e]
  · intro fin
    apply hi
    simp only [combine_single]
    let p (b : N.B) := H.subtype ⁻¹' N.blocks b
    have he : (p '' Set.range (fun v => g N.i v +ᵥ N.init N.i)).Finite := by
      refine fin.subset ?_
      rintro _ ⟨_,⟨v,rfl⟩,rfl⟩
      exact ⟨Multiplicative.ofAdd v,rfl⟩
    refine he.of_finite_image ?_
    rintro _ ⟨v,rfl⟩ _ ⟨u,rfl⟩ e
    exact detect_name N H (sub N.i (Multiplicative.ofAdd v)) e

theorem preimage_tests {S T : Type} [Group S] [Group T] (q : S →* T) (sur : Function.Surjective q)
    {E : Set T} {c : ℕ} (h : Joint.HasTests E c) : Joint.HasTests (q ⁻¹' E) c := by
  intro H
  obtain ⟨G,g₀,f,p,t,hp,sub,b⟩ := h H
  exact ⟨G,g₀,f,p.comp q,t,hp.comp sur,fun _ hv => sub _ hv,b⟩

set_option maxHeartbeats 1600000 in
theorem grid_tests_of_power (lift : PowerLift N g)
    (hi : (Set.range fun v => combine g (Pi.single N.i v) +ᵥ N.init N.i).Infinite) :
    ∃ C, Joint.HasTests {v : Grid N.coords | Relates N.blocks N.anchor N.init
        (fun j => g j) v.toAdd} C := by
  obtain ⟨H,D,pos,A,sub,act⟩ := lift
  letI := grid_fg N
  letI := coord_fg N N.i
  letI : Group.FG (Split N) := Group.fg_of_surjective (split_surj N)
  letI := split_tf N
  let B (j : J) (u : CG N j) := H.subtype ⁻¹' chosen N g j u
  have bfin (j : J) (u : CG N j) : (B j u).Finite :=
    (N.finite _).preimage (AddSubgroup.subtype_injective H).injOn
  have ffin : (H.subtype ⁻¹' N.anchor).Finite :=
    N.ancfin.preimage (AddSubgroup.subtype_injective H).injOn
  obtain ⟨C,hC⟩ := Joint.block_tests (B N.i) (fun j : Rest N => B j.val)
    (H.subtype ⁻¹' N.anchor) (marked_orbit N g H sub hi) (bfin N.i) (fun _ => bfin _) ffin
    pos A (axis N N.i) (fun j => axis N j.val) (act N.i) (fun j => act j.val)
  refine ⟨C,(preimage_tests (splitGrid N) (split_surj N) hC).mono ?_⟩
  rintro v ⟨a,ha,y,hy,h⟩
  have ym (j : J) : y j ∈ H := sub j (Multiplicative.ofAdd (v.toAdd j)) (hy j)
  have am : a ∈ H := by
    rw [eq_neg_iff_add_eq_zero.mpr h]
    exact H.neg_mem (H.sum_mem (fun j _ => ym j))
  refine ⟨⟨y N.i,ym N.i⟩,hy N.i,⟨a,am⟩,ha,
      fun j => ⟨y j.val,ym j.val⟩,(fun j => hy j.val),?_⟩
  apply H.subtype_injective
  rw [map_add,map_add,map_sum,map_zero]
  change y N.i + (a + ∑ j : Rest N, y j.val) = 0
  rw [add_left_comm,← Finset.sum_subtype (Finset.univ.erase N.i)
      (show ∀ j, j ∈ Finset.univ.erase N.i ↔ j ≠ N.i by simp) y,
      Finset.add_sum_erase _ _ (Finset.mem_univ _)]
  exact h

theorem grid_tests (lift : (∀ v, Lifts N.blocks (combine g v)) → PowerLift N g)
    (h : ∀ v, Lifts N.blocks (combine g v))
    (hi : (Set.range fun v => combine g (Pi.single N.i v) +ᵥ N.init N.i).Infinite) :
    ∃ C, Joint.HasTests {v : Grid N.coords | Relates N.blocks N.anchor N.init
        (fun j => g j) v.toAdd} C := grid_tests_of_power N g (lift h) hi

end Dynamics.JointRotation
