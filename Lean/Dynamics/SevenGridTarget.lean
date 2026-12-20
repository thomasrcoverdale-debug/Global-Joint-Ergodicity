import Dynamics.SevenGrid
import Dynamics.SevenLiftEdge

/-! # Reindex the counted square from any row to another

The reindexing is a fibre bijection. Both target maps in the lower row
use the same source label. The identities are pointwise on one good
square, simultaneously for all labels. -/
open MeasureTheory ProbabilityTheory
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Profiles
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 1600

variable {U Q Y I N : Type} [MeasurableSpace U] [MeasurableSpace Q] [MeasurableSpace Y]
    [Fintype I] {ρ : Measure Q} {κ : Kernel U Y} [IsMarkovKernel κ]
    {ξ : Kernel Q (I → Y)} [IsMarkovKernel ξ] {e : I → Q → U}
    {L : N → Y → ℂ} {D : N → Set U} {E : N → I → U → Set Q} {A : Set Q}

theorem MatchingRow.follows {q : Q}
    (r : MatchingRow ρ κ L D E A (fun j => e j q) (ξ q))
    {w : I → Option N} (hw : Assignment ρ L D E A (fun j => e j q) (ξ q) w) (i j : I) :
    target ρ ξ e L D E A i j (q,w i) = (e j q,w j) := by
  have h := r.selected i ⟨w i,hw.1 i⟩
  exact Prod.ext rfl (congrFun (r.unique h.2 hw i h.1) j)

def ReindexGrid (ρ : Measure Q) (ξ : Kernel Q (I → Y)) (e : I → Q → U)
    (L : N → Y → ℂ) (D : N → Set U) (E : N → I → U → Set Q) (A : Set Q)
    (p q : I → Q) : Prop :=
  ∀ a s d j : I, ∃ φ : Fibre ρ D E A (e s (p a)) ≃ Fibre ρ D E A (e s (p d)),
    ∀ l, target ρ ξ e L D E A a d (q s,l.val) = (e s (p d),(φ l).val) ∧
      target ρ ξ e L D E A a d (q j,(target ρ ξ e L D E A s j (p a,l.val)).2) =
        target ρ ξ e L D E A s j (p d,(φ l).val)

theorem reindex_grid {p q : I → Q}
    (meet : ∀ i j, e j (p i) = e i (q j))
    (r : ∀ i, MatchingRow ρ κ L D E A (fun j => e j (p i)) (ξ (p i)))
    (c : ∀ j, MatchingRow ρ κ L D E A (fun i => e i (q j)) (ξ (q j)))
    (g : ExactGrid (fun i => ξ (p i)) (fun j => ξ (q j))) :
    ReindexGrid ρ ξ e L D E A p q := by
  have cm (j) : (fun i => e j (p i)) = (fun i => e i (q j)) := funext fun i => meet i j
  have c' (j) : MatchingRow ρ κ L D E A (fun i => e j (p i)) (ξ (q j)) := by
    rw [cm]; exact c j
  intro a s d j
  have perm : ∃ φ : Fibre ρ D E A (e s (p a)) ≃ Fibre ρ D E A (e s (p d)),
      ∀ l, target ρ ξ e L D E A a d (q s,l.val) = (e s (p d),(φ l).val) := by
    rw [meet,meet]
    exact ⟨(c s).equiv a d,(c s).target_eq a d⟩
  obtain ⟨φ,hφ⟩ := perm
  refine ⟨φ,fun l => ⟨hφ l,?_⟩⟩
  obtain ⟨w,⟨init,rows,cols⟩,_⟩ := MatchingRow.complete_grid
    (t := fun i j => e j (p i)) r c' g a s l
  have hor (i) := (r i).follows (rows i) s j
  have vert (k) : target ρ ξ e L D E A a d (q k,w a k) = (e k (p d),w d k) := by
    have h := cols k
    rw [cm] at h
    rw [meet]
    exact (c k).follows h a d
  have bot : w d s = (φ l).val := by
    have he := vert s
    rw [init,hφ] at he
    exact congrArg Prod.snd he.symm
  rw [← init,hor]
  change target ρ ξ e L D E A a d (q j,w a j) = _
  rw [vert,← bot,hor]

end Dynamics.JointRotation.Join.Profiles
