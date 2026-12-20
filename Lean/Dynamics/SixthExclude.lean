import Dynamics.SixthShift
import Dynamics.SixthFiniteNarrow
import Dynamics.SixthShiftTests

/-! # Full rounding events have vanishing mass for absolutely continuous limits

A finite set of translations covers the entire rounding range.
Translate the finite tests along with the residue origins. This allows
the original narrow boxes to be used even at a rounding boundary. -/
open MeasureTheory Filter Topology Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation
open Dynamics.Joint.Strip Offset
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1600
variable {ι J : Type} [Fintype ι] [Fintype J] {ρ : ℕ → Times ι → ℝ}

theorem rounded_zero (hl : ∀ n, Law (ρ n)) (ac : CountableAC ρ)
    (e : J ↪ ι ⊕ ι) (N : Names J)
    (g : ∀ j, Joint.Strip.Lattice (N.coords.I j) →+ N.P)
    (lift : ∀ v, Lifts N.blocks (combine g v))
    (inf : (Set.range fun v => combine g (Pi.single N.i v) +ᵥ N.init N.i).Infinite) :
    Tendsto (fun n => Joint.Strip.mass (twice (ρ n)) (roundedEvent (readSlots e) N g))
      atTop (𝓝 0) := by
  obtain ⟨C,h⟩ := grid_tests N g (powerLift N g) lift inf
  have ht : Joint.HasTests (relationSet N g) C := h
  obtain ⟨F,hF⟩ := finite_narrow N.coords
  apply finite_mass_zero (fun n => double_prob (q := ρ n) (hl n)) F
    (portion N.coords e (relationSet N g))
  · rintro x ⟨res,rel⟩
    let v := roundedLayout (readSlots e) N.coords x
    obtain ⟨u,hu,near⟩ := hF v (fun j => rounded_bound _ _)
    refine ⟨u,hu,portion_mem (v := v) rel ?_ near⟩
    intro j
    change readSlots e x j = N.coords.d j + N.coords.q j *
      ((readSlots e x j - N.coords.d j) / N.coords.q j)
    rw [Int.mul_ediv_cancel' (res j)]
    omega
  · intro u _
    exact small_event_ac hl ac (boxes_small (boxes (shifted N.coords u) e)
      (shift_tests ht u) (fun _ hx => hx))

theorem excludes_fixed (hl : ∀ n, Law (ρ n)) (ac : CountableAC ρ) (e : J ↪ ι ⊕ ι) :
    ¬ FixedRelation (readSlots e) (fun n => twice (ρ n)) := by
  rintro ⟨N,g,_,lift,inf,_,pos⟩
  exact pos.ne ((rounded_zero hl ac e N g lift inf).limsup_eq.symm)

end Dynamics.JointRotation
