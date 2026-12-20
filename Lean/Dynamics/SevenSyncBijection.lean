import Dynamics.SevenSyncRow

/-! # Additive matching of every pair of slots

The unique row completing an eligible label is independent of the slot
used to reconstruct it. Products of completions give the completion of
the sum because phases can be changed independently on all slots.
-/
open MeasureTheory ProbabilityTheory Filter
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Profiles.MatchingRow
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 1800
variable {U Q Y I N : Type} [MeasurableSpace U] [MeasurableSpace Q]
    [MeasurableSpace Y] [Fintype I]
    {ρ : Measure Q} {κ : Kernel U Y} [IsMarkovKernel κ]
    {L : N → Y → ℂ} {D : N → Set U} {E : N → I → U → Set Q}
    {A : Set Q} {t : I → U} {σ : Measure (I → Y)} [IsProbabilityMeasure σ]
    (r : MatchingRow ρ κ L D E A t σ)

def labelAt (i j : I) (n : Fibre ρ D E A (t i)) : Fibre ρ D E A (t j) :=
  ⟨(r.complete i n).exists.choose j,(r.complete i n).exists.choose_spec.2.1 j⟩

theorem assignment (i : I) (n : Fibre ρ D E A (t i)) :
    Assignment ρ L D E A t σ (fun j => (r.labelAt i j n).val) :=
  (r.complete i n).exists.choose_spec.2

theorem labelAt_self (i : I) (n : Fibre ρ D E A (t i)) : r.labelAt i i n = n :=
  Subtype.ext (r.complete i n).exists.choose_spec.1

theorem labelAt_trans (i j k : I) (n : Fibre ρ D E A (t i)) :
    r.labelAt j k (r.labelAt i j n) = r.labelAt i k n := by
  have eq := r.unique (r.assignment j (r.labelAt i j n)) (r.assignment i n)
    j (congrArg Subtype.val (r.labelAt_self j _))
  exact Subtype.ext (congrFun eq k)

def equiv (i j : I) : Fibre ρ D E A (t i) ≃ Fibre ρ D E A (t j) where
  toFun := r.labelAt i j
  invFun := r.labelAt j i
  left_inv n := (r.labelAt_trans i j i n).trans (r.labelAt_self i n)
  right_inv n := (r.labelAt_trans j i j n).trans (r.labelAt_self j n)

theorem labelAt_add (pos : 0 < ρ A) (i j : I) (m n : Fibre ρ D E A (t i)) :
    r.labelAt i j ((r.system i).addLabel pos m n) =
      (r.system j).addLabel pos (r.labelAt i j m) (r.labelAt i j n) := by
  let a (k : I) := (r.system k).addLabel pos (r.labelAt i k m) (r.labelAt i k n)
  have hw : Assignment ρ L D E A t σ (fun k => (a k).val) :=
    r.change_phase ((r.assignment i m).2.mul (r.assignment i n).2)
      (fun k => (a k).property) (fun k => ((r.system k).add_rep pos _ _).symm)
  have e := r.unique (r.assignment i ((r.system i).addLabel pos m n)) hw i
    (by dsimp [a]; rw [r.labelAt_self,r.labelAt_self,r.labelAt_self])
  exact Subtype.ext (congrFun e j)

def matching (pos : 0 < ρ A) (i j : I) :
    letI := (r.system i).group pos
    letI := (r.system j).group pos
    Fibre ρ D E A (t i) ≃+ Fibre ρ D E A (t j) := by
  letI := (r.system i).group pos
  letI := (r.system j).group pos
  exact { toEquiv := r.equiv i j, map_add' := r.labelAt_add pos i j }

end Dynamics.JointRotation.Join.Profiles.MatchingRow
