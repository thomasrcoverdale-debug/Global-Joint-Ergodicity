import Dynamics.JBoxes
import Dynamics.JFlagship
import Dynamics.JSepSmall

/-! # Theorem A via narrow strips
Finite tests are required only for the unrounded block relation in its
own lattice. A return lying inside the original strip picks the unique
rounded lattice point from the larger event in Theorem D. This retains
the margin needed to cover the return by compact rotation tests.
-/

open Filter MeasureTheory Topology
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation
open Dynamics.Joint.Strip

variable {ι X : Type} [Fintype ι]

/-- Verify the covering input on the *actual support* of a transported
fibre. The rounded relation without a narrow-strip condition is larger
and is not assumed to be small. -/
theorem small_transported
    (boxes : ∀ {J : Type} [Fintype J] (c : Coordinates J) (e : J ↪ ι ⊕ ι), Boxes c e)
    (tests : ∀ {J : Type} [Fintype J] (N : Names J)
      (g : ∀ j, Joint.Strip.Lattice (N.coords.I j) →+ N.P),
      (∀ v, Lifts N.blocks (combine g v)) →
      (Set.range fun v => combine g (Pi.single N.i v) +ᵥ N.init N.i).Infinite →
      ∃ C, Joint.HasTests {v : Grid N.coords | Relates N.blocks N.anchor N.init
        (fun j => ⇑(g j)) (Multiplicative.toAdd v)} C)
    {J : Type} [Fintype J] {e : J ↪ ι ⊕ ι} {S : Set (PairTimes ι)}
    (h : Transported (readSlots e) S) : SmallEvent S := by
  cases h with
  | mk N r hr hs w name s R motion lift marked point =>
    obtain ⟨g,hg,hi,he⟩ := extend_blocks (time := readSlots e) (d := N.coords.d)
      (q := N.coords.q) (anchor := N.anchor) N.coords.dense hr hs name s R motion lift N.i marked
    have inf : (Set.range fun v => combine g (Pi.single N.i v) +ᵥ N.init N.i).Infinite := by
      simp only [combine_single]
      exact hi
    obtain ⟨C,ht⟩ := tests N g (combine_lifts N.blocks g hg) inf
    refine boxes_small (boxes N.coords e) ht ?_
    intro n hn
    obtain ⟨v,eqs,valid,act⟩ := point n hn
    obtain ⟨m,eqm,hrel⟩ := he (show n ∈ Before (readSlots e) N.coords.d N.coords.q
      N.coords.θ r N.blocks N.anchor N.init w from ⟨v,eqs,valid,act.to_relation⟩)
    have eq : (fun j => rounded (N.coords.θ j) (m j)) = v := by
      funext j
      have same : m j = (v j).1 := mul_left_cancel₀ (N.coords.pos j).ne'
        (add_left_cancel ((eqm j).symm.trans (eqs j)))
      rw [same]
      exact strip_round (hr j) (hs j) (valid j)
    rw [eq] at hrel
    exact ⟨Multiplicative.ofAdd v,hrel,eqs,fun j => (valid j).trans (hs j)⟩

/-- First fix the choice of shifts and rotation fibre with positive
upper mass, then apply the compact tests on this single support. -/
theorem excludes_local_narrow {ρ : ℕ → Times ι → ℝ} (hl : ∀ n, Law (ρ n))
    (hc : Cancels ρ)
    (boxes : ∀ {J : Type} [Fintype J] (c : Coordinates J) (e : J ↪ ι ⊕ ι), Boxes c e)
    (tests : ∀ {J : Type} [Fintype J] (N : Names J)
      (g : ∀ j, Joint.Strip.Lattice (N.coords.I j) →+ N.P),
      (∀ v, Lifts N.blocks (combine g v)) →
      (Set.range fun v => combine g (Pi.single N.i v) +ᵥ N.init N.i).Infinite →
      ∃ C, Joint.HasTests {v : Grid N.coords | Relates N.blocks N.anchor N.init
        (fun j => ⇑(g j)) (Multiplicative.toAdd v)} C) :
    ¬ LocalWitness ρ := by
  rintro ⟨J,jt,e,Z,A,atp,mz,ν,nf,p,hb,hm,hg,hp⟩
  have law n := double_prob (q := ρ n) (hl n)
  have bound a n z := (Joint.Strip.weighted (law n) (hb a z)).2
  obtain ⟨a,ha⟩ := fixed_choice (fun a n => ∫ z, mean (twice (ρ n)) (p a z) ∂ν)
    (fun a n => integral_nonneg (fun z => (bound a n z).1)) hp
  obtain ⟨z,hz,h⟩ := fixed_fiber (fun n z => mean (twice (ρ n)) (p a z))
    (hm a) (bound a) _ (hg a) ha
  have small := small_transported boxes tests hz
  obtain ⟨δ,hd,hfreq⟩ := h.mono (fun n => Joint.Strip.mass_mono (s := {x | 0 < p a z x})
    (law n) (hb a z) (fun _ h => h))
  exact hfreq ((small_event_limit hl hc small δ hd).mono fun _ h => not_le.mpr h)

/-- The conditional global Fourier criterion. The inverse joining
statement and the pair spectral input are explicit hypotheses. The
lattice and rotation hypotheses are independent of the sampling law. -/
theorem global_iff_of_boxes {ρ : ℕ → Times ι → ℝ} (hl : ∀ n, Law (ρ n))
    (boxes : ∀ {J : Type} [Fintype J] (c : Coordinates J) (e : J ↪ ι ⊕ ι), Boxes c e)
    (tests : ∀ {J : Type} [Fintype J] (N : Names J)
      (g : ∀ j, Joint.Strip.Lattice (N.coords.I j) →+ N.P),
      (∀ v, Lifts N.blocks (combine g v)) →
      (Set.range fun v => combine g (Pi.single N.i v) +ᵥ N.init N.i).Infinite →
      ∃ C, Joint.HasTests {v : Grid N.coords | Relates N.blocks N.anchor N.init
        (fun j => ⇑(g j)) (Multiplicative.toAdd v)} C)
    (sys : ∀ {Y : Type} [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
      (V : ι → Equiv.Perm Y), (∀ i, Ergodic (V i) ν) →
      (∀ i, Measurable ⇑(V i)⁻¹) → (∀ i j, Commute (V i) (V j)) →
      PairSpectra ν V ∧ Reconstruct ν V) : Global ρ ↔ Cancels ρ := by
  refine ⟨necessity,?_⟩
  intro hc Y _ ν _ V he hi co f hf hb
  obtain ⟨ps,inv⟩ := sys ν V he hi co
  have hp : PairTests ν V ρ :=
    fun i j ne x y hx hy => ((ps i j ne x y hx hy).limit hl hc).2
  have pk : PureTests ν V ρ := fun g hg bg =>
    (doubled_iff hl he hi (fun i => (hg i).1.1) bg).mpr (pure_point hl hc he hi hg)
  apply (doubled_iff hl he hi hf hb).mp
  exact Classical.byContradiction fun bad =>
    excludes_local_narrow hl hc boxes tests (inv ρ hl hp pk f hf hb bad)

end Dynamics.JointRotation
