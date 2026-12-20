import Dynamics.SevenSyncGroup

/-! # Transport of the actual eligible group under a motion of fibres

Preservation of occurrence is tested separately in each global and
each slot. The positive event defining the group may be chosen later. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Profiles
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 1900

variable {U Q Y I N : Type} [MeasurableSpace U] [MeasurableSpace Q]
  [MeasurableSpace Y] [Fintype I]

def ListedLine (κ : Kernel U Y) (L : N → Y → ℂ)
    (D : N → Set U) (E : N → I → U → Set Q) (t : U) (b : Q) (i : I) (f : Y → ℂ) :=
  ∃ n, listed D E t b i n ∧ LineEq (κ t) f (symbol L n)

structure Motion (ρ : Measure Q) (κ : Kernel U Y) (L : N → Y → ℂ) (D : N → Set U)
    (E : N → I → U → Set Q) (t r : U) (T : Y ≃ᵐ Y) : Prop where
  source : LocalSystem ρ κ L D E t
  target : LocalSystem ρ κ L D E r
  map : MeasurePreserving T (κ t) (κ r)
  onList : ∀ i, ∀ᵐ b ∂ρ, ∀ f, ListedLine κ L D E r b i f ↔
    ListedLine κ L D E t b i (fun x => f (T x))

namespace Motion
variable {ρ : Measure Q} {κ : Kernel U Y} [IsMarkovKernel κ] {L : N → Y → ℂ}
    {D : N → Set U} {E : N → I → U → Set Q} {A : Set Q} {t r : U} {T : Y ≃ᵐ Y}
    (h : Motion ρ κ L D E t r T)
include h

theorem pull (pos : 0 < ρ A) (l : Fibre ρ D E A r) :
    ∃ k : Fibre ρ D E A t, LineEq (κ t) (fun x => symbol L l.val (T x)) (symbol L k.val) := by
  suffices ∀ i, ∀ᵐ b ∂ρ, b ∈ A →
      ListedLine κ L D E t b i (fun x => symbol L l.val (T x)) by
    obtain ⟨k,hk,eq⟩ := h.source.represented pos this
    exact ⟨⟨k,hk⟩,eq⟩
  intro i
  filter_upwards [h.onList i,(eligible_listed_iff pos h.target.inhabited).mp l.property i]
    with b hb hl ab
  exact (hb _).mp ⟨l.val,hl ab,LineEq.refl⟩

omit [IsMarkovKernel κ] in
theorem symm : Motion ρ κ L D E r t T.symm := by
  refine ⟨h.target,h.source,h.map.symm T,fun i => ?_⟩
  filter_upwards [h.onList i] with b hb f
  simpa only [MeasurableEquiv.symm_apply_apply] using (hb (fun x => f (T.symm x))).symm

theorem push (pos : 0 < ρ A) (l : Fibre ρ D E A t) :
    ∃ k : Fibre ρ D E A r, LineEq (κ t) (fun x => symbol L k.val (T x)) (symbol L l.val) := by
  obtain ⟨k,eq⟩ := h.symm.pull pos l
  refine ⟨k,?_⟩
  simpa only [MeasurableEquiv.symm_apply_apply] using eq.symm.pull h.map

theorem detect {l k : Fibre ρ D E A r}
    (eq : LineEq (κ t) (fun x => symbol L l.val (T x)) (fun x => symbol L k.val (T x))) :
    l = k := by
  apply h.target.fibre_unique
  simpa only [MeasurableEquiv.apply_symm_apply] using eq.pull h.symm.map

theorem transport (pos : 0 < ρ A) :
    letI := h.source.group pos
    letI := h.target.group pos
    ∃ a : Fibre ρ D E A t ≃+ Fibre ρ D E A r, ∀ l,
      LineEq (κ t) (fun x => symbol L (a l).val (T x)) (symbol L l.val) := by
  letI := h.source.group pos
  letI := h.target.group pos
  choose a eq using h.push pos
  have inj : Function.Injective a := by
    intro l k e
    have he := eq l
    rw [e] at he
    exact h.source.fibre_unique (he.symm.trans (eq k))
  have sur : Function.Surjective a := by
    intro l
    obtain ⟨k,hk⟩ := h.pull pos l
    exact ⟨k,h.detect ((eq k).trans hk.symm)⟩
  have add (l k) : a (l+k) = a l + a k := by
    apply h.detect
    refine (eq _).trans ((h.source.add_line pos l k).symm.trans ?_)
    exact ((eq l).symm.mul (eq k).symm).trans ((h.target.add_line pos _ _).pull h.map)
  exact ⟨{ Equiv.ofBijective a ⟨inj,sur⟩ with map_add' := add },eq⟩

end Motion
end Dynamics.JointRotation.Join.Profiles
