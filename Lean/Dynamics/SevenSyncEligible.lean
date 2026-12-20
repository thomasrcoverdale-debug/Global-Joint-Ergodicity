import Dynamics.SevenSync
import Dynamics.SevenBase

/-! # A common label space over a chosen set of global parameters -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical InnerProductSpace
noncomputable section
namespace Dynamics.JointRotation.Join.Profiles
open Plane.Shared
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 1800

variable {I N U Q Y : Type} [MeasurableSpace U] [MeasurableSpace Q] [MeasurableSpace Y]
   {ν : Measure U} {ρ : Measure Q} {D : N → Set U} {E : N → I → U → Set Q}
   {A : Set Q} {L : N → Y → ℂ}

def eligible (ρ : Measure Q) (D : N → Set U) (E : N → I → U → Set Q)
    (A : Set Q) (t : U) : Option N → Prop
  | none => True
  | some n => t ∈ D n ∧ ∀ i, A ≤ᵐ[ρ] E n i t

def symbol (L : N → Y → ℂ) : Option N → Y → ℂ
  | none => fun _ => 1
  | some n => L n

abbrev Fibre (ρ : Measure Q) (D : N → Set U) (E : N → I → U → Set Q) (A : Set Q) (t : U) :=
  {n : Option N // eligible ρ D E A t n}

theorem eligible_measurable [Countable I] [SFinite ρ]
    (he : ∀ n i, MeasurableSet {z : U × Q | z.2 ∈ E n i z.1})
    (hd : ∀ n, MeasurableSet (D n)) (ha : MeasurableSet A) (n : Option N) :
    MeasurableSet {t | eligible ρ D E A t n} := by
  cases n with
  | none => exact MeasurableSet.univ
  | some n =>
    change MeasurableSet {t | t ∈ D n ∧ ∀ i, A ≤ᵐ[ρ] E n i t}
    refine (hd n).inter ?_
    change MeasurableSet {t | ∀ i, A ≤ᵐ[ρ] E n i t}
    rw [setOf_forall]
    apply MeasurableSet.iInter
    intro i
    have hm : Measurable (fun t => ρ (A \ E n i t)) :=
      measurable_measure_prodMk_left (ν := ρ) ((measurable_snd ha).diff (he n i))
    have eq : {t | A ≤ᵐ[ρ] E n i t} = {t | ρ (A \ E n i t) = 0} := by
      ext t
      exact ae_le_set
    rw [eq]
    exact hm (measurableSet_singleton _)

omit [MeasurableSpace U] in
theorem eligible_congr {n m : N} {t u : U} (hn : eligible ρ D E A t (some n))
    (hm : u ∈ D m) (pair : ∀ i, E n i t =ᵐ[ρ] E m i u) :
    eligible ρ D E A u (some m) :=
  ⟨hm,fun i => (hn.2 i).trans_eq (pair i)⟩

end Dynamics.JointRotation.Join.Profiles
