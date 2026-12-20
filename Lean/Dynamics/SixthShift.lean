import Dynamics.SixthLattice
import Dynamics.SixthFlagships
/-! # Translation of the rounding coordinates and finite subadditivity -/
open MeasureTheory Filter Topology Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation
open Dynamics.Joint.Strip Offset
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1600
variable {ι J : Type} [Fintype ι] [Fintype J] {ρ : ℕ → Times ι → ℝ}

def shifted (c : Coordinates J) (u : Grid c) : Coordinates J :=
  { c with d := fun j => c.d j + c.q j * (u.toAdd j).1 }

def portion (c : Coordinates J) (e : J ↪ ι ⊕ ι) (R : Set (Grid c)) (u : Grid c) :
    Set (PairTimes ι) :=
  {n | ∃ v : Grid c, v * u ∈ R ∧ Narrow (shifted c u) e n v}

omit [Fintype ι] [Fintype J] in
theorem portion_mem {c : Coordinates J} {e : J ↪ ι ⊕ ι} {R : Set (Grid c)}
    {u v : Grid c} {n : PairTimes ι} (hv : v ∈ R)
    (eq : ∀ j, readSlots e n j = c.d j + c.q j * (v.toAdd j).1)
    (near : ∀ j, ‖stripMap (c.θ j) (v.toAdd j - u.toAdd j)‖ < 1/4) :
    n ∈ portion c e R u := by
  refine ⟨v / u,by rwa [div_mul_cancel],?_,?_⟩
  · intro j
    change readSlots e n j = c.d j + c.q j * (u.toAdd j).1 +
      c.q j * ((v.toAdd j).1 - (u.toAdd j).1)
    rw [eq]
    ring
  · exact near

theorem finite_mass_zero {A T : Type} {q : ℕ → A → ℝ}
    (law : ∀ n, (∀ x, 0 ≤ q n x) ∧ HasSum (q n) 1) (F : Finset T)
    (P : T → Set A) (S : Set A) (sub : ∀ x ∈ S, ∃ u ∈ F, x ∈ P u)
    (zero : ∀ u ∈ F, Tendsto (fun n => Joint.Strip.mass (q n) (P u)) atTop (𝓝 0)) :
    Tendsto (fun n => Joint.Strip.mass (q n) S) atTop (𝓝 0) := by
  have lim : Tendsto (fun n => ∑ u ∈ F, Joint.Strip.mass (q n) (P u)) atTop (𝓝 0) := by
    simpa using tendsto_finset_sum F zero
  let w := fun n (R : Set A) x => q n x * R.indicator (fun _ => (1:ℝ)) x
  have pos (n) (R : Set A) x : 0 ≤ w n R x := by
    refine mul_nonneg ((law n).1 x) ?_
    by_cases h : x ∈ R <;> simp [h]
  have hs (n) (R : Set A) : Summable (w n R) :=
    (weighted (law n) (u := R.indicator fun _ => (1:ℝ))
      (fun x => by by_cases h : x ∈ R <;> simp [h])).1
  refine squeeze_zero (fun n => tsum_nonneg (pos n S)) (fun n => ?_) lim
  have hw (u) (_ : u ∈ F) : Summable ((fun u => w n (P u)) u) := hs n (P u)
  change (∑' x, w n S x) ≤ ∑ u ∈ F, ∑' x, w n (P u) x
  rw [← Summable.tsum_finsetSum hw]
  apply (hs n S).tsum_le_tsum _ (summable_sum hw)
  intro x
  by_cases hx : x ∈ S
  · obtain ⟨u,hu,hp⟩ := sub x hx
    have le := single_le_sum (f := fun a => w n (P a) x) (fun i _ => pos n (P i) x) hu
    simpa only [w,Set.indicator_of_mem hx,Set.indicator_of_mem hp] using le
  · have z : w n S x = 0 := by simp [w,hx]
    rw [z]
    exact sum_nonneg fun _ _ => pos n _ _

end Dynamics.JointRotation
