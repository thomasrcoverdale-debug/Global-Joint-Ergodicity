import Dynamics.SevenSyncClosed

/-! # The group structure on actual eligible indices

Addition realizes multiplication of the representatives up to a phase.
The same countable index type can therefore be used for the counting
law and the group at every typical parameter. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical InnerProductSpace ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation.Join.Profiles.LocalSystem
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 1800
variable {U Q Y I N : Type} [MeasurableSpace U] [MeasurableSpace Q]
  [MeasurableSpace Y] [Fintype I]
  {ρ : Measure Q} {κ : Kernel U Y} [IsMarkovKernel κ] {L : N → Y → ℂ} {D : N → Set U}
  {E : N → I → U → Set Q} {A : Set Q} {t : U} (h : LocalSystem ρ κ L D E t) (pos : 0 < ρ A)

def addLabel (l m : Fibre ρ D E A t) : Fibre ρ D E A t :=
  let p := h.mul_closed pos l.property m.property
  ⟨p.choose,p.choose_spec.1⟩

def inverseLabel (l : Fibre ρ D E A t) : Fibre ρ D E A t :=
  let p := h.star_closed pos l.property
  ⟨p.choose,p.choose_spec.1⟩

theorem add_rep (l m : Fibre ρ D E A t) :
    LineEq (κ t) (fun y => symbol L l.val y * symbol L m.val y)
      (symbol L (h.addLabel pos l m).val) :=
  (h.mul_closed pos l.property m.property).choose_spec.2

theorem inverse_rep (l : Fibre ρ D E A t) :
    LineEq (κ t) (fun y => conj (symbol L l.val y)) (symbol L (h.inverseLabel pos l).val) :=
  (h.star_closed pos l.property).choose_spec.2

include h in
theorem fibre_unique {l m : Fibre ρ D E A t}
    (eq : LineEq (κ t) (symbol L l.val) (symbol L m.val)) : l = m :=
  Subtype.ext (h.unique (eligible_domain l.property) (eligible_domain m.property) eq)

private theorem add_assoc_rep (l m n : Fibre ρ D E A t) :
    h.addLabel pos (h.addLabel pos l m) n = h.addLabel pos l (h.addLabel pos m n) := by
  apply h.fibre_unique
  refine (h.add_rep pos _ n).symm.trans ?_
  refine ((h.add_rep pos l m).symm.mul (.refl (a := symbol L n.val))).trans ?_
  refine LineEq.trans (.of_ae (ae_of_all _ fun y =>
    mul_assoc (symbol L l.val y) (symbol L m.val y) (symbol L n.val y))) ?_
  exact (LineEq.refl.mul (h.add_rep pos m n)).trans (h.add_rep pos l _)

private theorem add_comm_rep (l m : Fibre ρ D E A t) :
    h.addLabel pos l m = h.addLabel pos m l := by
  apply h.fibre_unique
  refine (h.add_rep pos l m).symm.trans ?_
  exact (LineEq.of_ae (ae_of_all _ fun _ => mul_comm _ _)).trans (h.add_rep pos m l)

private theorem zero_add_rep (l : Fibre ρ D E A t) :
    h.addLabel pos ⟨none,trivial⟩ l = l := by
  apply h.fibre_unique
  exact (h.add_rep pos _ l).symm.trans (.of_ae (ae_of_all _ fun _ => one_mul _))

private theorem inverse_add_rep (l : Fibre ρ D E A t) :
    h.addLabel pos (h.inverseLabel pos l) l = ⟨none,trivial⟩ := by
  apply h.fibre_unique
  refine (h.add_rep pos _ l).symm.trans ?_
  refine ((h.inverse_rep pos l).symm.mul (.refl (a := symbol L l.val))).trans (.of_ae ?_)
  filter_upwards with y
  change conj (symbol L l.val y) * symbol L l.val y = 1
  rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,h.unit]
  norm_num

def group : AddCommGroup (Fibre ρ D E A t) :=
  letI : Zero (Fibre ρ D E A t) := ⟨⟨none,trivial⟩⟩
  letI : Add (Fibre ρ D E A t) := ⟨h.addLabel pos⟩
  letI : Neg (Fibre ρ D E A t) := ⟨h.inverseLabel pos⟩
  {
  add_assoc := h.add_assoc_rep pos
  add_comm := h.add_comm_rep pos
  zero_add := h.zero_add_rep pos
  add_zero l := (h.add_comm_rep pos l _).trans (h.zero_add_rep pos l)
  neg_add_cancel := h.inverse_add_rep pos
  nsmul := nsmulRec
  zsmul := zsmulRec }

theorem zero_val :
    letI := h.group pos
    (0 : Fibre ρ D E A t).val = none := rfl

theorem add_line (l m : Fibre ρ D E A t) :
    letI := h.group pos
    LineEq (κ t) (fun y => symbol L l.val y * symbol L m.val y) (symbol L (l+m).val) :=
  h.add_rep pos l m

theorem center (l : Fibre ρ D E A t) :
    letI := h.group pos
    l ≠ 0 → (∫ y, symbol L l.val y ∂κ t) = 0 := by
  intro hn
  have ne : none ≠ l.val := fun e => hn (Subtype.ext e.symm)
  have orth := h.orth none l.val (mem_univ _) (eligible_domain l.property)
  simpa [symbol,RCLike.inner_apply,ne] using orth

end Dynamics.JointRotation.Join.Profiles.LocalSystem
