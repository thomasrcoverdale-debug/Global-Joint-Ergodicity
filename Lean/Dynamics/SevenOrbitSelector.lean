import Dynamics.SevenOrbitMotion
import Dynamics.SevenLiftTarget

/-! # Measurable time action on the counted label space

Select a label by testing equality of the pulled-back line in the
source cell. On each good cell this agrees with every pointwise
isomorphism satisfying the phase equation. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Profiles
open Dynamics.Joint.Strip.Labels
set_option maxHeartbeats 255000
set_option synthInstance.maxSize 1900
variable {U Q Y I N : Type} [MeasurableSpace U] [MeasurableSpace Q]
  [MeasurableSpace Y] [Fintype I]
  {ν : Measure U} {ρ : Measure Q} {κ : Kernel U Y} [IsMarkovKernel κ]
  {ξ : Kernel Q (I → Y)} {e : I → Q → U} {K : I → Kernel U Q}
  {π : Kernel Q Q} {L : N → Y → ℂ} {D : N → Set U}
  {W : I → N → Set Q} {E : N → I → U → Set Q}
  {A : Set Q} {P : U → U} {T : Y ≃ᵐ Y} {t : U}

def timeIndex (ρ : Measure Q) (κ : Kernel U Y) (L : N → Y → ℂ)
    (D : N → Set U) (E : N → I → U → Set Q) (A : Set Q) (P : U → U) (T : Y ≃ᵐ Y)
    (n : Option N) : U → Option N :=
  uniquePick (fun t m => eligible ρ D E A (P t) m ∧
    LineEq (κ t) (fun x => symbol L m (T x)) (symbol L n)) none

def timeLabel (ρ : Measure Q) (κ : Kernel U Y) (L : N → Y → ℂ)
    (D : N → Set U) (E : N → I → U → Set Q) (A : Set Q) (P : U → U) (T : Y ≃ᵐ Y)
    (z : U × Option N) : U × Option N :=
  (P z.1,timeIndex ρ κ L D E A P T z.2 z.1)

theorem Motion.index_eq (h : Motion ρ κ L D E t (P t) T) {n m : Option N}
    (hm : eligible ρ D E A (P t) m)
    (eq : LineEq (κ t) (fun x => symbol L m (T x)) (symbol L n)) :
    timeIndex ρ κ L D E A P T n t = m := by
  let R := fun t m => eligible ρ D E A (P t) m ∧
    LineEq (κ t) (fun x => symbol L m (T x)) (symbol L n)
  have uniq : ∃! k, R t k := by
    refine ⟨m,⟨hm,eq⟩,fun k hk => ?_⟩
    exact congrArg Subtype.val
      (h.detect (A := A) (l := ⟨k,hk.1⟩) (k := ⟨m,hm⟩) (hk.2.trans eq.symm))
  exact uniq.unique (pick_spec (R := R) (p := t) none uniq) ⟨hm,eq⟩

theorem Motion.index_line (h : Motion ρ κ L D E t (P t) T)
    (pos : 0 < ρ A) {n : Option N} (hn : eligible ρ D E A t n) :
    let m := timeIndex ρ κ L D E A P T n t
    eligible ρ D E A (P t) m ∧ LineEq (κ t) (fun x => symbol L m (T x)) (symbol L n) := by
  obtain ⟨k,hk⟩ := h.push pos ⟨n,hn⟩
  dsimp only
  rw [h.index_eq k.property hk]
  exact ⟨k.property,hk⟩

theorem Motion.label_bijection (h : Motion ρ κ L D E t (P t) T) (pos : 0 < ρ A) :
    ∃ a : Fibre ρ D E A t ≃ Fibre ρ D E A (P t), ∀ l,
      timeLabel ρ κ L D E A P T (t,l.val) = (P t,(a l).val) := by
  letI := h.source.group pos
  letI := h.target.group pos
  obtain ⟨a,ha⟩ := h.transport pos
  exact ⟨a.toEquiv,fun l => Prod.ext rfl (h.index_eq (a l).property (ha l))⟩

end Dynamics.JointRotation.Join.Profiles
