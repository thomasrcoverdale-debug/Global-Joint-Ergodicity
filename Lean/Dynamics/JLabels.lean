import Dynamics.JTorusBoxGrid
import Dynamics.JSepSingle
import Dynamics.JWeightLimit
open Filter MeasureTheory Topology
open scoped BigOperators ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation
variable {ι X A : Type} [Fintype ι]

open Dynamics.Joint.Strip
open scoped Classical
variable {G M : Type} [CommGroup G] [AddCommGroup M] [DistribMulAction G M] [FaithfulSMul G M]

def integralCoords (ι : Type) : Coordinates ι where
  I _ := Empty
  finite _ := inferInstance
  θ _ _ := 0
  dense _ := Function.Surjective.denseRange fun y => ⟨0, Subsingleton.elim _ _⟩
  d _ := 0
  q _ := 1
  pos _ := by decide

def individualNames (G : Type) [CommGroup G] [DistribMulAction G M] [FaithfulSMul G M]
    (z : ι → M) (i : ι) : Names ι where
  coords := integralCoords ι
  B := M
  P := Additive G
  L := M
  faith := ⟨fun {x y} he => Additive.toMul.injective
    (eq_of_smul_eq_smul (m₁ := x.toMul) (m₂ := y.toMul) he)⟩
  blocks b := {b}
  finite _ := Set.finite_singleton _
  nonempty _ := Set.singleton_nonempty _
  disjoint _ _ h := Set.disjoint_singleton.mpr h
  anchor := {0}
  ancfin := Set.finite_singleton _
  init := z
  i := i

def oneGenerator (a : G) : Joint.Strip.Lattice Empty →+ Additive G where
  toFun v := Additive.ofMul (a ^ v.1)
  map_zero' := by simp
  map_add' v w := by simp [zpow_add]

set_option maxHeartbeats 1200000 in
theorem labeled_small {J : Type} [Fintype J] (e : J ↪ ι ⊕ ι)
    (a : J → G) (z : J → M) (i : J) (inf : (Set.range fun n : ℤ => (a i ^ n) • z i).Infinite)
    {S : Set (PairTimes ι)}
    (rel : ∀ p ∈ S, ∑ j, (a j ^ slot p (e j)) • z j = 0) : SmallEvent S := by
  let N := individualNames G z i
  let g : ∀ j, Joint.Strip.Lattice (N.coords.I j) →+ N.P := fun j => oneGenerator (G := G) (a j)
  have one (b : N.B) : (N.blocks b).Subsingleton := Set.subsingleton_singleton
  have lift (v : ∀ j, Joint.Strip.Lattice (N.coords.I j)) : Lifts N.blocks (combine g v) := by
    let u : Additive G := combine g v
    refine ⟨DistribMulAction.toAddEquiv M u.toMul,fun b => ?_⟩
    exact Set.image_singleton
  have marked : (Set.range fun v => combine g (Pi.single N.i v) +ᵥ N.init N.i).Infinite := by
    apply inf.mono
    rintro _ ⟨m,rfl⟩
    refine ⟨(show Joint.Strip.Lattice Empty from (m,0)),?_⟩
    dsimp only
    rw [combine_single]; rfl
  obtain ⟨C,test⟩ := singleton_grid_tests N g one lift marked
  refine boxes_small (boxes_no_auxiliary N.coords e (fun j => inferInstanceAs (IsEmpty Empty))) test ?_
  intro p hp
  let v : ∀ j, Joint.Strip.Lattice (N.coords.I j) := fun j => (slot p (e j),0)
  refine ⟨Multiplicative.ofAdd v,?_,?_,?_⟩
  · refine ⟨(0 : M),rfl,fun j => (a j ^ slot p (e j)) • z j,fun j => rfl,?_⟩
    exact (zero_add _).trans (rel p hp)
  · intro j
    change _ = 0 + 1 * slot p (e j)
    simp [readSlots]
  · intro j
    have hz : stripMap (N.coords.θ j) (v j) = 0 := by
      exact funext (fun (t : Empty) => t.elim)
    change ‖stripMap (N.coords.θ j) (v j)‖ < _
    rw [hz,norm_zero]
    norm_num

