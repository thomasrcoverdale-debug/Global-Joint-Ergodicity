import Dynamics.JBoxes
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

open Filter MeasureTheory Topology
open scoped BigOperators Classical Function
noncomputable section
namespace Dynamics.JointRotation

open Dynamics.Joint.Strip
variable {J ι G : Type} [Fintype J] [Fintype ι] [Group G] [Fintype G]

abbrev Res (m : J → ℕ) := ∀ j, Multiplicative (ZMod (m j))

def keys (m : J → ℕ) (e : J ↪ ι ⊕ ι) (i : ι ⊕ ι) : Res m :=
  fun j => if e j = i then Multiplicative.ofAdd (1 : ZMod (m j)) else 1

omit [Fintype J] in
theorem walk_residue (m : J → ℕ) (e : J ↪ ι ⊕ ι) (n : PairTimes ι) (j : J) :
    walk (fun i => keys m e (.inl i)) (fun i => keys m e (.inr i)) n j =
    Multiplicative.ofAdd ((readSlots e n j : ℤ) : ZMod (m j)) := by
  have p (a : ℤ) : (Multiplicative.ofAdd (1 : ZMod (m j))) ^ a =
      Multiplicative.ofAdd (a : ZMod (m j)) := by
    change Multiplicative.ofAdd (a • (1 : ZMod (m j))) = _
    simp
  rw [walk,Pi.mul_apply,Finset.prod_apply,Finset.prod_apply]
  cases h : e j <;>
    simp [Pi.pow_apply,keys,h,readSlots,slot,ite_pow,p]

omit [Fintype J] in
theorem walk_residue_surjective (m : J → ℕ) [∀ j, NeZero (m j)] (e : J ↪ ι ⊕ ι) :
    Function.Surjective (walk (fun i => keys m e (.inl i)) (fun i => keys m e (.inr i))) := by
  intro x
  let g := fun j => ((Multiplicative.toAdd (x j)).val : ℤ)
  let s := Function.extend e g (fun _ => 0)
  let n : PairTimes ι := (fun i => s (.inl i), fun i => s (.inr i))
  have eq (j) : readSlots e n j = g j := by
    calc
      _ = s (e j) := by unfold readSlots slot; cases e j <;> rfl
      _ = _ := e.injective.extend_apply _ _ _
  refine ⟨n,funext fun j => ?_⟩
  rw [walk_residue,eq]
  simp [g]

omit [Fintype J] in
theorem res_separates (m : J → ℕ) [∀ j, NeZero (m j)]
    [TopologicalSpace (Res m)] [DiscreteTopology (Res m)] : separates (Res m) := by
  intro x y hxy
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hxy
  let χ : Res m →* Circle := {
    toFun := fun z => ZMod.toCircle (Multiplicative.toAdd (z j))
    map_one' := AddChar.map_zero_eq_one _
    map_mul' := fun u v => ZMod.toCircle.map_add_eq_mul _ _ }
  refine ⟨χ,continuous_of_discreteTopology,?_⟩
  intro h
  exact hj (Multiplicative.toAdd.injective (ZMod.injective_toCircle h))

variable {K : Type} [CommGroup K] [MeasurableSpace K] [MeasurableMul K]
def fiberBox {A : Type} [Group A] (q : A →* G) (f : A → K) (i : G) :=
  {x | ∃ v, q v = i ∧ f v = x}

omit [Fintype G] in
theorem fiber_eq {A : Type} [Group A] (q : A →* G) (f : A → K)
    (sur : Function.Surjective q) (shift : ∀ u v, f (u*v) = (f u / f 1) * f v)
    (μ : Measure K) [μ.IsMulLeftInvariant] (i : G) :
    μ.real (fiberBox q f i) = μ.real (fiberBox q f 1) := by
  obtain ⟨u,rfl⟩ := sur i
  have heq : (fun y => (f u / f 1) * y) ⁻¹' fiberBox q f (q u) = fiberBox q f 1 := by
    ext x
    constructor
    · rintro ⟨v,hv,he⟩
      refine ⟨u⁻¹*v,by rw [map_mul,map_inv,hv,inv_mul_cancel],?_⟩
      apply mul_left_cancel (a := (f u / f 1))
      rw [← shift,mul_inv_cancel_left]
      exact he
    · rintro ⟨v,hv,rfl⟩
      exact ⟨u*v,by rw [map_mul,hv,mul_one],shift _ _⟩
  rw [← heq]
  exact congrArg ENNReal.toReal (measure_preimage_mul μ _ _).symm

