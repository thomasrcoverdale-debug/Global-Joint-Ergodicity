import Dynamics.EightSeqRestricted
import Dynamics.EightSeqJensen
import Dynamics.EightSeqReturn

/-! # Simultaneous restricted recurrence for individually ergodic systems
Condition (i) implies the stated lower bounds for finite lists of systems
to which Theorem B applies. The systems may use different probability spaces. -/
open Filter MeasureTheory Topology Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Recurrence
open Diagonal Convergence
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 1900

variable {ι J : Type} [Fintype ι] [Fintype J] {ρ : ℕ → Times ι → ℝ}
    {B : ℕ → Set (Times ι)}

theorem restricted_recurrence (hl : ∀ n, Law (ρ n)) (ac : SubsequenceAC ρ)
    (h : Restricted ρ B) (X : J → Type) [∀ j, MeasurableSpace (X j)]
    (μ : ∀ j, Measure (X j)) [∀ j, IsProbabilityMeasure (μ j)]
    (U : ∀ j, ι → Equiv.Perm (X j)) (he : ∀ j i, Ergodic (U j i) (μ j))
    (hi : ∀ j i, Measurable ⇑(U j i)⁻¹) (co : ∀ j i k, Commute (U j i) (U j k))
    (A : ∀ j, Set (X j)) (ha : ∀ j, MeasurableSet (A j)) {ε : ℝ} (hε : 0 < ε) :
    Positive ρ (fun n => B n ∩ {m | ∀ j, (μ j).real (A j) ^ (Fintype.card ι + 1) - ε <
      (μ j).real (intersection (U j) (A j) m)}) := by
  have hu j i := Pres.of_ergodic (he j i) (hi j i)
  let f := fun j => ind (A j)
  have mf (j) : Measurable (f j) := measurable_const.indicator (ha j)
  let p := fun j => project (μ j) (U j) (f j)
  let C := fun j => corr (μ j) (U j) (f j) (fun _ => f j)
  let K := fun j => corr (μ j) (U j) (f j) (fun _ => p j)
  have b (j m) : ‖C j m - K j m‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    have bc : ‖C j m‖ ≤ 1 := corr_bound _ _ (ind_le _) (fun _ => ind_le _) _
    have bk : ‖K j m‖ ≤ 1 := corr_bound _ _ (ind_le _) (fun _ => project_bound _ _ _) _
    linarith
  have near (j) : Tendsto (K j) (bohr ι) (𝓝 (K j 0)) :=
    corr_return (hu j) (mf j) (ind_le _) (fun i => project_approx (he j) (hi j) (co j) i _)
      (fun _ => project_bound _ _ _)
  have err (j) : Tendsto (fun n => ∑' m, ρ n m * ‖C j m - K j m‖) atTop (𝓝 0) := by
    have hf : EssentialTest (μ j) (f j) :=
      BM.essential ⟨mf j,1,zero_le_one,ind_le _⟩
    have eq := corr_congr (hu j) (Filter.EventuallyEq.rfl (f := f j))
      (fun _ => project_ae (μ := μ j) (U j) (mf j) (ind_le _))
    unfold K
    rw [show corr (μ j) (U j) (f j) (fun _ => p j) = _ from eq]
    exact equation16 hl ac (he j) (hi j) (co j) hf (fun _ => hf)
  have res := simultaneous hl h b (fun j => projected_lower (μ j) (U j) (ha j)) near err hε
  apply res.mono hl
  intro n m hm
  refine ⟨hm.1,fun j => ?_⟩
  have eq : (C j m).re = (μ j).real (intersection (U j) (A j) m) := by
    rw [show C j m = _ from corr_indicator (hu j) (ha j) m,Complex.ofReal_re]
  exact (hm.2 j).trans_eq eq

end Dynamics.JointRotation.Recurrence
