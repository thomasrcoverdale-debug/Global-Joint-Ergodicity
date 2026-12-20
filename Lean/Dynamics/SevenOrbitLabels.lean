import Dynamics.SevenOrbitSelector
import Dynamics.SevenLiftCountPair
import Dynamics.SixthLocalEvent

/-! # Measurable time action on the counted label space

Select a label by testing equality of the pulled-back line in the
source cell. On each good cell this agrees with every pointwise
isomorphism satisfying the phase equation. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Profiles
open Dynamics.Joint.Strip.Labels
set_option maxHeartbeats 375000
set_option synthInstance.maxSize 1900
variable {U Q Y I N : Type} [MeasurableSpace U] [MeasurableSpace Q]
  [MeasurableSpace Y] [Fintype I]
  {ν : Measure U} {ρ : Measure Q} {κ : Kernel U Y} [IsMarkovKernel κ]
  {ξ : Kernel Q (I → Y)} {e : I → Q → U} {K : I → Kernel U Q}
  {π : Kernel Q Q} {L : N → Y → ℂ} {D : N → Set U}
  {W : I → N → Set Q} {E : N → I → U → Set Q}
  {A : Set Q} {P : U → U} {T : Y ≃ᵐ Y} {t : U}

variable [Countable N] [MeasurableSpace (Option N)] [SFinite ρ]

theorem FixedBase.timeIndex_meas (h : FixedBase ν ρ κ ξ e K π L D W E)
    (ha : MeasurableSet A) (mp : Measurable P) (T : Y ≃ᵐ Y) (n : Option N) :
    Measurable (timeIndex ρ κ L D E A P T n) := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (Nat.lt_of_lt_of_le (by decide : 0 < 3) h.card)
  have ms (l) : Measurable (symbol L l) := by
    cases l with
    | none => exact measurable_const
    | some a => exact (h.orth.bm i (some a)).1
  have us (l) (y) : ‖symbol L l y‖ = 1 := by
    cases l with
    | none => exact norm_one
    | some a => exact h.unit a y
  apply measurable_pick
  intro m
  refine (mp (eligible_measurable h.sets h.dom ha m)).inter ?_
  exact measurableSet_lineEq_kernel (ν := κ) (f := fun _ x => symbol L m (T x))
    (g := fun _ => symbol L n) ((ms m).comp (T.measurable.comp measurable_snd))
    (fun _ _ => us m _) ((ms n).comp measurable_snd)

variable [MeasurableSingletonClass (Option N)]

theorem FixedBase.timeLabel_meas (h : FixedBase ν ρ κ ξ e K π L D W E)
    (ha : MeasurableSet A) (mp : Measurable P) (T : Y ≃ᵐ Y) :
    Measurable (timeLabel ρ κ L D E A P T) :=
  (mp.comp measurable_fst).prodMk
    (measurable_from_prod_countable fun n => h.timeIndex_meas ha mp T n)

theorem FixedBase.timeLabel_pres (h : FixedBase ν ρ κ ξ e K π L D W E)
    (ha : MeasurableSet A) (pos : 0 < ρ A) (mp : MeasurePreserving P ν ν)
    (motion : ∀ᵐ t ∂ν, Motion ρ κ L D E t (P t) T) :
    MeasurePreserving (timeLabel ρ κ L D E A P T)
      (Counted.law ν (domains ρ D E A)) (Counted.law ν (domains ρ D E A)) := by
  have md : ∀ n, MeasurableSet (domains ρ D E A n) := eligible_measurable h.sets h.dom ha
  let V := domains ρ D E A
  have eq : ∀ᵐ t ∂ν, ∃ a : Counted.Fibre V (id t) ≃ Counted.Fibre V (P t), ∀ l,
      timeLabel ρ κ L D E A P T (t,l.val) = Counted.lab V (P t) (a l) :=
    motion.mono fun _ ht => ht.label_bijection pos
  have law : Counted.pull V id = V := rfl
  have mp' := Counted.target_pres (x := id) (D := V) md measurable_id mp
    (h.timeLabel_meas ha mp.measurable T) eq
  rw [law] at mp'
  exact mp' 

end Dynamics.JointRotation.Join.Profiles
