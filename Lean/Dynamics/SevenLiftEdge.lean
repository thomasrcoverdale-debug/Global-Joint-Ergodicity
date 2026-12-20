import Dynamics.SevenLiftTarget
import Dynamics.SevenLiftCountFamily
import Dynamics.SevenSyncBijection

/-! # Counted transitions of matched row assignments
Selecting the matching tuple measurably agrees on each good row with
the algebraic matching. The resulting counted pair law reverses under
swapping the chosen slots, for almost every global in the chosen set. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Profiles
open Dynamics.Joint.Strip.Labels Dynamics.Joint.Support
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 2200

variable {U Q Y I N : Type} [MeasurableSpace U] [MeasurableSpace Q]
  [MeasurableSpace Y] [Fintype I]
  {ν : Measure U} {ρ : Measure Q} {κ : Kernel U Y}
  {ξ : Kernel Q (I → Y)} {e : I → Q → U} {K : I → Kernel U Q}
  {π : Kernel Q Q} {L : N → Y → ℂ} {D : N → Set U}
  {W : I → N → Set Q} {E : N → I → U → Set Q}
  {A : Set Q} [IsMarkovKernel ξ]

theorem MatchingRow.target_eq [IsMarkovKernel κ] {q : Q}
    (r : MatchingRow ρ κ L D E A (fun j => e j q) (ξ q)) (i j : I)
    (n : Fibre ρ D E A (e i q)) :
    target ρ ξ e L D E A i j (q,n.val) = (e j q,(r.labelAt i j n).val) := by
  have hs := r.selected i n
  have eq := r.unique hs.2 (r.assignment i n) i
    (hs.1.trans (congrArg Subtype.val (r.labelAt_self i n)).symm)
  exact Prod.ext rfl (congrFun eq j)

theorem MatchingRow.reverse_target [IsMarkovKernel κ] {q : Q}
    (r : MatchingRow ρ κ L D E A (fun j => e j q) (ξ q)) (i j : I)
    (n : Fibre ρ D E A (e i q)) :
    target ρ ξ e L D E A j i (q,(r.labelAt i j n).val) = (e i q,n.val) := by
  rw [r.target_eq j i _,r.labelAt_trans,r.labelAt_self]

namespace FixedBase
variable [Countable N] [MeasurableSpace (Option N)] [MeasurableSingletonClass (Option N)]
  [StandardBorelSpace U] [StandardBorelSpace Q] [Nonempty Q]
  [IsProbabilityMeasure ρ] [IsMarkovKernel π]
  (h : FixedBase ν ρ κ ξ e K π L D W E) (ha : MeasurableSet A)

def step (i j : I) : Kernel (Q × U × Option N) (U × Option N) :=
  Counted.globalMove π (h.meas i) (h.target_meas ha i j)

instance (i j : I) : IsMarkovKernel (h.step ha i j) := by
  unfold step
  infer_instance

theorem step_pair {b : Q} (i j : I) (hb : MeasurePreserving (e i) (π b) ν) :
    Counted.law ν (domains ρ D E A) ⊗ₘ atGlobal (h.step ha i j) b =
      (Counted.law (π b) (Counted.pull (domains ρ D E A) (e i))).map
        (fun w => (Counted.source (e i) w,target ρ ξ e L D E A i j w)) := by
  unfold step
  rw [Measure.compProd_congr (Counted.globalMove_eq π _ (h.meas i)
    (h.target_meas ha i j) b hb)]
  exact Counted.move_pair (eligible_measurable h.sets h.dom ha) hb (h.target_meas ha i j)

variable [IsMarkovKernel κ] [IsProbabilityMeasure ν]

theorem step_reverse {S : Set (Set (N × U))} [Countable S] {P : S → Set Q}
    (part : ProfilePartition ν ρ D E S P) :
    ∀ᵐ b ∂ρ, b ∈ A → ∀ i j,
      (Counted.law ν (domains ρ D E A) ⊗ₘ atGlobal (h.step ha i j) b).map Prod.swap =
        Counted.law ν (domains ρ D E A) ⊗ₘ atGlobal (h.step ha j i) b := by
  filter_upwards [h.side,h.matching_rows part A] with b hb hr ab i j
  refine Counted.global_reverse π (eligible_measurable h.sets h.dom ha) (h.meas i)
    (h.meas j) (h.target_meas ha i j) (h.target_meas ha j i) b (hb i) (hb j) ?_
  filter_upwards [hr ab] with q hq
  exact ⟨hq.equiv i j,fun n => ⟨hq.target_eq i j n,hq.reverse_target i j n⟩⟩

end FixedBase
end Dynamics.JointRotation.Join.Profiles
