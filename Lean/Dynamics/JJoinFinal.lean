import Dynamics.JJoinBlock
import Dynamics.JJoinChoice

/-! # The last implication in Theorem D
Starting from finitely many choices with positive total upper mass and
transported fibre data, obtain one fixed family of rounded lattice
permutations and an infinite marked orbit. All data precede the upper
limit. Encoding of the selected time coordinates is the map `time`.
-/

open MeasureTheory Filter Topology
open scoped Classical
noncomputable section
namespace Dynamics.Joint.Strip
variable {X J : Type} [Fintype J]

section
variable {B P L : Type} [AddCommGroup P] [AddAction P B] [AddCommGroup L]
    {D : J → Type}

/-- The transfer of a zero sum in an actual fibre along a
name-preserving isomorphism. No simultaneous measurable choice is used. -/
def InFiber (blocks : B → Set L) (anchor : Set L) (init : J → B)
    (w : ∀ j, Lattice (D j) → P) (v : ∀ j, Lattice (D j)) : Prop :=
  ∃ (G : Type) (_ : AddCommGroup G) (e : G ≃+ L) (z : G) (ℓ : J → G),
    e z ∈ anchor ∧ (∀ j, e (ℓ j) ∈ blocks (w j (v j) +ᵥ init j)) ∧
    z + ∑ j, ℓ j = 0

theorem InFiber.to_relation {blocks : B → Set L} {anchor : Set L} {init : J → B}
    {w : ∀ j, Lattice (D j) → P} {v : ∀ j, Lattice (D j)}
    (h : InFiber blocks anchor init w v) :
    Relates blocks anchor init w v := by
  obtain ⟨G,a,e,z,ℓ,hz,hℓ,he⟩ := h
  refine ⟨e z,hz,fun j => e (ℓ j),hℓ,?_⟩
  simpa only [map_add,map_sum,map_zero] using congrArg e he

def combine (g : ∀ j, Lattice (D j) →+ P) : (∀ j, Lattice (D j)) →+ P where
  toFun v := ∑ j, g j (v j)
  map_zero' := by simp
  map_add' x y := by simp [Finset.sum_add_distrib]

theorem combine_lifts (blocks : B → Set L) (g : ∀ j, Lattice (D j) →+ P)
    (h : ∀ j v, Lifts blocks (g j v)) (v : ∀ j, Lattice (D j)) :
    Lifts blocks (combine g v) := by
  have go (s : Finset J) : Lifts blocks (∑ j ∈ s, g j (v j)) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      exact ⟨AddEquiv.refl L,fun b => by simp⟩
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj]
      exact (h j _).add ih
  exact go Finset.univ

/-- Inserting the jth summand in the full lattice recovers exactly
the permutation used in that slot. -/
theorem combine_single (g : ∀ j, Lattice (D j) →+ P)
    (j : J) (v : Lattice (D j)) : combine g (Pi.single j v) = g j v := by
  change ∑ k, g k ((Pi.single j v : ∀ k, Lattice (D k)) k) = _
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    rw [Pi.single_eq_of_ne hk, map_zero]
  · simp
end

structure Coordinates (J : Type) where
  I : J → Type
  [finite : ∀ j, Fintype (I j)]
  θ : ∀ j, I j → ℝ
  dense : ∀ j, DenseRange (stripMap (θ j))
  d : J → ℤ
  q : J → ℤ
  pos : ∀ j, 0 < q j

attribute [instance] Coordinates.finite

/-- All fixed data except for the local versus global choice of action. -/
structure Names (J : Type) where
  coords : Coordinates J
  B : Type
  P : Type
  L : Type
  [comm : AddCommGroup P]
  [labels : AddCommGroup L]
  [act : AddAction P B]
  [faith : FaithfulVAdd P B]
  blocks : B → Set L
  finite : ∀ b, (blocks b).Finite
  nonempty : ∀ b, (blocks b).Nonempty
  disjoint : ∀ b b', b ≠ b' → Disjoint (blocks b) (blocks b')
  anchor : Set L
  ancfin : anchor.Finite
  init : J → B
  i : J

attribute [instance] Names.comm Names.labels Names.act Names.faith

/-- Data obtained after selecting the rotation pieces. No global
homomorphisms or rounded obstruction are assumed. -/
inductive Transported (time : X → J → ℤ) (support : Set X) : Prop where
  | mk (N : Names J) {H Q : Type} [MetricSpace H] [AddCommGroup Q] [AddAction Q H]
    [IsIsometricVAdd Q H]
    (r : J → ℝ) (hr : ∀ j, 0 < r j) (hs : ∀ j, r j < 1/4)
    (w : ∀ j, Lattice (N.coords.I j) → N.P)
    (name : N.B → H)
    (s : ∀ j, Lattice (N.coords.I j) →+ Q) (R : ∀ j, Lattice (N.coords.I j) → Q)
    (motion : ∀ j, Motion (stripMap (N.coords.θ j)) (r j) (w j) name (s j) (R j))
    (lift : ∀ j v, ‖stripMap (N.coords.θ j) v‖ < r j → Lifts N.blocks (w j v))
    (marked : ((fun v => w N.i v +ᵥ N.init N.i) ''
      {v | ‖stripMap (N.coords.θ N.i) v‖ < r N.i}).Infinite)
    (point : ∀ n ∈ support, ∃ v : ∀ j, Lattice (N.coords.I j),
      (∀ j, time n j = N.coords.d j + N.coords.q j * (v j).1) ∧
      (∀ j, ‖stripMap (N.coords.θ j) (v j)‖ < r j) ∧
      InFiber N.blocks N.anchor N.init w v)

/-- Equation (7). The marked index is fixed before measuring the event,
and has infinitely many images under its own summand. -/
def Obstruction (time : X → J → ℤ) (ρ : ℕ → X → ℝ) : Prop :=
  ∃ N : Names J, ∃ g : ∀ j, Lattice (N.coords.I j) →+ N.P,
    (∀ v, Lifts N.blocks (combine g v)) ∧
    (Set.range fun v => combine g (Pi.single N.i v) +ᵥ N.init N.i).Infinite ∧
    Positive (fun n => mass (ρ n) (Event time N.coords.d N.coords.q N.coords.θ
      N.blocks N.anchor N.init g))

variable {time : X → J → ℤ} {ρ : ℕ → X → ℝ}

theorem local_to_fixed (law : ∀ N, (∀ x, 0 ≤ ρ N x) ∧ HasSum (ρ N) 1)
    (p : X → ℝ) (bound : ∀ x, p x ∈ Set.Icc (0:ℝ) 1)
    (ht : Transported time {x | 0 < p x})
    (h : Positive (fun n => mean (ρ n) p)) : Obstruction time ρ := by
  cases ht with
  | mk N r hr hs w name s R motion lift marked point =>
    obtain ⟨g,hg,hi,he⟩ := extend_blocks (time := time) (d := N.coords.d)
      (q := N.coords.q) (anchor := N.anchor) N.coords.dense hr hs name s R motion lift N.i marked
    refine ⟨N,g,combine_lifts N.blocks g hg,?_,?_⟩
    · simp only [combine_single]; exact hi
    · apply h.mono
      intro n
      refine mass_mono (law n) bound (fun x hx => he ?_)
      obtain ⟨v,eq,valid,act⟩ := point x hx
      exact ⟨v,eq,valid,act.to_relation⟩

/-- Conditional final implication of Theorem D. The tuples of shifts
and pieces are indexed by A. Neither the tuple nor the rotation
coordinate is selected anew at each sample size. -/
theorem fixed_obstruction {Z A : Type} [Fintype A]
    [MeasurableSpace Z] {μ : Measure Z} [IsFiniteMeasure μ]
    (law : ∀ N, (∀ x, 0 ≤ ρ N x) ∧ HasSum (ρ N) 1)
    (p : A → Z → X → ℝ) (b : ∀ a z x, p a z x ∈ Set.Icc (0:ℝ) 1)
    (meas : ∀ a N, AEStronglyMeasurable (fun z => mean (ρ N) (p a z)) μ)
    (good : ∀ a, ∀ᵐ z ∂μ, Transported time {x | 0 < p a z x})
    (positive : Positive (fun n => ∑ a, ∫ z, mean (ρ n) (p a z) ∂μ)) :
    Obstruction time ρ := by
  have hb a n z := (weighted (law n) (b a z)).2
  obtain ⟨a,ha⟩ := fixed_choice (fun a n => ∫ z, mean (ρ n) (p a z) ∂μ)
    (fun a n => integral_nonneg (fun z => (hb a n z).1)) positive
  obtain ⟨z,hz,h⟩ := fixed_fiber (fun n z => mean (ρ n) (p a z))
    (meas a) (hb a) _ (good a) ha
  exact local_to_fixed law (p a z) (b a z) hz h

end Dynamics.Joint.Strip

