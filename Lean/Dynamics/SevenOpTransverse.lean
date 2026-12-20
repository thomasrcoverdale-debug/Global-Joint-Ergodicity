import Dynamics.SevenOpCross
import Dynamics.SevenLiftGrid
import Dynamics.SevenLiftTriple

/-! # Transverse invariance on one conditional square
A law of a row and two column codes suffices. The proof counts from
the top row and uses grid compatibility to count from the bottom. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal
noncomputable section
namespace Dynamics.JointRotation.Join.Profiles.FixedBase
open Dynamics.Joint.Strip.Labels Dynamics.Joint.Support
set_option maxHeartbeats 2800000
set_option synthInstance.maxSize 2400

variable {U Q Y I N Ω R : Type} [MeasurableSpace U] [MeasurableSpace Q]
  [MeasurableSpace Y] [MeasurableSpace Ω] [MeasurableSpace R] [Fintype I]
  {ν : Measure U} {ρ : Measure Q} {κ : Kernel U Y}
  {ξ : Kernel Q (I → Y)} {e : I → Q → U} {K : I → Kernel U Q}
  {π : Kernel Q Q} {L : N → Y → ℂ} {D : N → Set U}
  {W : I → N → Set Q} {E : N → I → U → Set Q}
  {A : Set Q} [IsMarkovKernel ξ]
  [Countable N] [MeasurableSpace (Option N)] [MeasurableSingletonClass (Option N)]
  [StandardBorelSpace U] [StandardBorelSpace Q] [Nonempty Q]
  [IsProbabilityMeasure ρ] [IsMarkovKernel π]
  (h : FixedBase ν ρ κ ξ e K π L D W E) (ha : MeasurableSet A)

theorem step_transverse {η : Measure Ω} {b t : Q} (p q : I → Ω → Q)
    (ht : ∀ i, MeasurePreserving (e i) (π t) ν)
    (hb : ∀ i, MeasurePreserving (e i) (π b) ν)
    (hp : ∀ i, MeasurePreserving (p i) η (π t)) (mq : ∀ i, Measurable (q i))
    (grid : ∀ᵐ ω ∂η, ReindexGrid ρ ξ e L D E A (fun i => p i ω) (fun i => q i ω))
    (a d i j : I) {C : Q → R} (mC : Measurable C)
    {F : R × Option N → U × Option N} (mF : Measurable F)
    (proj : ∀ r n, target ρ ξ e L D E A a d (r,n) = F (C r,n))
    (triple : η.map (fun w => (p a w,C (q i w),C (q j w))) =
      π t ⊗ₘ Counted.columns (π b) (e a) (h.meas i) (h.meas j) mC) :
    both (atGlobal (h.step ha a d) b) ∘ₘ
      (Counted.law ν (domains ρ D E A) ⊗ₘ atGlobal (h.step ha i j) t) =
    Counted.law ν (domains ρ D E A) ⊗ₘ atGlobal (h.step ha i j) t := by
  have md : ∀ n, MeasurableSet (domains ρ D E A n) := eligible_measurable h.sets h.dom ha
  refine Eq.trans (Counted.cross md (h.meas i) (h.meas j) (h.meas a) mC
    (h.target_meas ha i j) (h.target_meas ha a d) mF (fun _ _ => rfl) proj
    (ht i) (ht j) (hb a)) ?_
  have lift := Counted.map_triple md (h.meas i) (hp a).measurable
    (mC.comp (mq i)) (mC.comp (mq j)) triple _ (Counted.corner_meas mF (h.target_meas ha i j))
  rw [← lift,h.step_grid ha p q ht hp mq grid a i d j]
  simp only [Counted.corner,Function.comp_apply,proj]

end Dynamics.JointRotation.Join.Profiles.FixedBase
