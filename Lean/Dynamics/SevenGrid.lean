import Dynamics.SevenSyncBijection
import Dynamics.FifthTransportSquare

/-! # Unique simultaneous labeling from any cell of a parameter square

Begin with the column through the cell and extend horizontally through
each of its labels. Exactness propagates to every other column by the
proper-subset law on columns. This order uses the existing upper law.
-/
open MeasureTheory ProbabilityTheory
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Profiles
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 1200

variable {U Q Y I N : Type} [MeasurableSpace U] [MeasurableSpace Q]
    [MeasurableSpace Y] [Fintype I]
    {ρ : Measure Q} {κ : Kernel U Y} [IsMarkovKernel κ]
    {L : N → Y → ℂ} {D : N → Set U} {E : N → I → U → Set Q}
    {A : Set Q} {t : I → I → U} {R C : I → Measure (I → Y)}
    [∀ i, IsProbabilityMeasure (R i)] [∀ j, IsProbabilityMeasure (C j)]

def ExactGrid (R C : I → Measure (I → Y)) : Prop :=
  ∀ (f : I → I → Y → ℂ), (∀ i, ExactProduct (R i) (f i)) →
    ∀ s, ExactProduct (C s) (fun i => f i s) →
      ∀ j, ExactProduct (C j) (fun i => f i j)

namespace MatchingRow

variable (r : ∀ i, MatchingRow ρ κ L D E A (t i) (R i))
    (c : ∀ j, MatchingRow ρ κ L D E A (fun i => t i j) (C j))
    (g : ExactGrid R C)

include r c g in
theorem complete_grid (a s : I) (n : Fibre ρ D E A (t a s)) :
    ∃! w : I → I → Option N, w a s = n.val ∧
      (∀ i, Assignment ρ L D E A (t i) (R i) (w i)) ∧
      (∀ j, Assignment ρ L D E A (fun i => t i j) (C j) (fun i => w i j)) := by
  let v (i) := (c s).labelAt a i n
  let w (i j) := ((r i).labelAt s j (v i)).val
  have rw' (i) : Assignment ρ L D E A (t i) (R i) (w i) :=
    (r i).assignment s (v i)
  have eq (i) : w i s = (v i).val := congrArg Subtype.val ((r i).labelAt_self s _)
  have ini : w a s = n.val := (eq a).trans (congrArg Subtype.val ((c s).labelAt_self a n))
  have ex := g (fun i j => symbol L (w i j)) (fun i => (rw' i).2) s
  have start : ExactProduct (C s) (fun i => symbol L (w i s)) := by
    simp_rw [eq]
    exact ((c s).assignment a n).2
  have cw (j) : Assignment ρ L D E A (fun i => t i j) (C j) (fun i => w i j) :=
    ⟨fun i => (rw' i).1 j,ex start j⟩
  refine ⟨w,⟨ini,rw',cw⟩,?_⟩
  rintro w' ⟨init',rw'',cw'⟩
  have eqs := (c s).unique (cw' s) (cw s) a (init'.trans ini.symm)
  exact funext (fun i => (r i).unique (rw'' i) (rw' i) s (congrFun eqs i))

include g in
theorem grid_paths (a s d j : I) (n : Fibre ρ D E A (t a s)) :
    (c j).labelAt a d ((r a).labelAt s j n) =
      (r d).labelAt s j ((c s).labelAt a d n) := by
  obtain ⟨w,⟨init,rw',cw⟩,_⟩ := complete_grid r c g a s n
  have top := (r a).unique ((r a).assignment s n) (rw' a) s
    ((congrArg Subtype.val ((r a).labelAt_self s n)).trans init.symm)
  have left := (c s).unique ((c s).assignment a n) (cw s) a
    ((congrArg Subtype.val ((c s).labelAt_self a n)).trans init.symm)
  have right := (c j).unique ((c j).assignment a ((r a).labelAt s j n)) (cw j) a
    ((congrArg Subtype.val ((c j).labelAt_self a _)).trans (congrFun top j))
  have bot := (r d).unique ((r d).assignment s ((c s).labelAt a d n)) (rw' d) s
    ((congrArg Subtype.val ((r d).labelAt_self s _)).trans (congrFun left d))
  exact Subtype.ext ((congrFun right d).trans (congrFun bot j).symm)

end MatchingRow
end Dynamics.JointRotation.Join.Profiles
