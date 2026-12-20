import Dynamics.JJoinTransport
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Return strips to global block permutations (Sections 8.6–8.8)
Each slot has its own, possibly empty, list of irrational coordinates.
Disjointness and finiteness of the blocks are needed by the subsequent
separation theorem, not by the transfer of the relation. -/
open scoped Classical
noncomputable section
namespace Dynamics.Joint.Strip

abbrev Lattice (I : Type) := ℤ × (I → ℤ)

variable {I : Type} [Fintype I]

omit [Fintype I] in
def stripMap (θ : I → ℝ) : Lattice I →+ (I → ℝ) where
  toFun v i := (v.1:ℝ) * θ i - (v.2 i:ℝ)
  map_zero' := by ext i; simp
  map_add' x y := by
    ext i
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,Int.cast_add,add_mul]
    abel

omit [Fintype I] in
def rounded (θ : I → ℝ) (m : ℤ) : Lattice I :=
  (m,fun i => ⌊(m:ℝ) * θ i + 1/2⌋)

theorem strip_round {θ : I → ℝ} {v : Lattice I} {r : ℝ} (hr : 0 < r)
    (small : r < 1/4) (hv : ‖stripMap θ v‖ < r) : rounded θ v.1 = v := by
  refine Prod.ext rfl ?_
  funext i
  apply Int.floor_eq_iff.mpr
  have hi := (pi_norm_lt_iff hr).mp hv i
  rw [Real.norm_eq_abs] at hi
  change |(v.1:ℝ) * θ i - (v.2 i :ℝ)| < r at hi
  obtain ⟨a,b⟩ := abs_lt.mp hi
  constructor <;> linarith

variable {P B L : Type} [AddCommGroup P] [AddAction P B] [AddCommGroup L]

/-- A prescribed permutation of whole blocks has a label lift. -/
def Lifts (blocks : B → Set L) (p : P) : Prop :=
  ∃ e : L ≃+ L, ∀ b, e '' (blocks b) = blocks (p +ᵥ b)

theorem Lifts.add {blocks : B → Set L} {p q : P} (hp : Lifts blocks p)
    (hq : Lifts blocks q) : Lifts blocks (p+q) := by
  obtain ⟨e,he⟩ := hp
  obtain ⟨d,hd⟩ := hq
  refine ⟨d.trans e, fun b => ?_⟩
  change (e ∘ d) '' (blocks b) = _
  rw [Set.image_comp,hd,he,add_vadd]

variable {J : Type} [Fintype J] {D : J → Type} [∀ j, Fintype (D j)]
  {H Q : Type} [MetricSpace H] [AddCommGroup Q] [AddAction Q H]
  [IsIsometricVAdd Q H]

def Relates (blocks : B → Set L) (anchor : Set L) (init : J → B)
    (W : ∀ j, Lattice (D j) → P) (v : ∀ j, Lattice (D j)) : Prop :=
  ∃ z ∈ anchor, ∃ ℓ : J → L, (∀ j, ℓ j ∈ blocks (W j (v j) +ᵥ init j)) ∧
    z + ∑ j, ℓ j = 0

/-- The fixed rounded obstruction from (6)–(7), with the congruence
recorded by its quotient. The integer laws may include extra slots. -/
def Event {X : Type} (time : X → J → ℤ)
    (d q : J → ℤ) (θ : ∀ j, D j → ℝ)
    (blocks : B → Set L) (anchor : Set L) (init : J → B)
    (g : ∀ j, Lattice (D j) →+ P) : Set X :=
  {n | ∃ m : J → ℤ, (∀ j, time n j = d j + q j * m j) ∧
    Relates blocks anchor init (fun j => ⇑(g j)) (fun j => rounded (θ j) (m j))}

/-- Input on the strips before rounding or extending a single slot. -/
def Before {X : Type} (time : X → J → ℤ)
    (d q : J → ℤ) (θ : ∀ j, D j → ℝ) (r : J → ℝ)
    (blocks : B → Set L) (anchor : Set L) (init : J → B)
    (w : ∀ j, Lattice (D j) → P) : Set X :=
  {n | ∃ v : ∀ j, Lattice (D j), (∀ j, time n j = d j + q j * (v j).1) ∧
    (∀ j, ‖stripMap (θ j) (v j)‖ < r j) ∧ Relates blocks anchor init w v}

variable {X : Type} {time : X → J → ℤ}
    {d q : J → ℤ} {θ : ∀ j, D j → ℝ} {r : J → ℝ}
    {blocks : B → Set L} {anchor : Set L} {init : J → B}
    {w : ∀ j, Lattice (D j) → P}

/-- All extensions act on the same family of blocks. The marked index
retains its own infinite orbit, independently of the sampling laws. -/
theorem extend_blocks [FaithfulVAdd P B] (dense : ∀ j, DenseRange (stripMap (θ j)))
    (hr : ∀ j, 0 < r j) (small : ∀ j, r j < 1/4) (name : B → H)
    (s : ∀ j, Lattice (D j) →+ Q) (R : ∀ j, Lattice (D j) → Q)
    (motion : ∀ j, Motion (stripMap (θ j)) (r j) (w j) name (s j) (R j))
    (lift : ∀ j v, ‖stripMap (θ j) v‖ < r j → Lifts blocks (w j v))
    (i : J) (marked : ((fun v => w i v +ᵥ init i) ''
      {v | ‖stripMap (θ i) v‖ < r i}).Infinite) :
    ∃ g : ∀ j, Lattice (D j) →+ P,
      (∀ j v, Lifts blocks (g j v)) ∧
      (Set.range fun v => g i v +ᵥ init i).Infinite ∧
      Before time d q θ r blocks anchor init w ⊆ Event time d q θ blocks anchor init g := by
  choose g agree using (fun j => ((motion j).extension (dense j) (hr j)).exists)
  refine ⟨g, ?_, ?_, ?_⟩
  · intro j
    refine propagate (dense j) (hr j) (fun v => Lifts blocks (g j v)) ?_ ?_
    · intro a b ha hb
      rw [map_add]
      exact Lifts.add ha hb
    · intro a ha
      rw [agree j _ ha]
      exact lift j a ha
  · apply marked.mono
    rintro _ ⟨v,hv,rfl⟩
    exact ⟨v, by dsimp only; rw [agree i v hv]⟩
  · rintro n ⟨v,eqs,valid,z,hz,ℓ,hℓ,eq⟩
    refine ⟨fun j => (v j).1,eqs,z,hz,ℓ,?_,eq⟩
    intro j
    dsimp only
    rw [strip_round (hr j) (small j) (valid j),agree j _ (valid j)]
    exact hℓ j

end Dynamics.Joint.Strip
