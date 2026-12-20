import Dynamics.FifthSquareEnd
import Mathlib.Probability.Kernel.Condexp

/-!
# Canonical operator square

Take the conditional expectation kernel of the actual information field,
even if the field has no countable generator. Name all grouped entries
by their tuples of face maps. Neither parameter coding nor a choice of
coordinate maps is needed.
-/
open MeasureTheory ProbabilityTheory Filter
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Saturation.Inverse.Ordered.Axis
open Dynamics.JointRotation.Plane.Shared
set_option maxHeartbeats 450000
set_option synthInstance.maxSize 1536

/-- The label may be the identity equipped with the actual smaller
σ-field. Only the sampled space Ω has to be standard Borel. -/
theorem condition_field {Ω : Type} {H : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    [StandardBorelSpace Ω] [Nonempty Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : Measure Ω → Prop} (hh : H ≤ m)
    (run : ∀ {Q : Type} [MeasurableSpace Q] (q : Ω → Q), Measurable q → obs q = H →
      ∀ᵐ b ∂μ.map q, P (cells μ q b)) :
    ∀ᵐ w ∂μ, P (condExpKernel μ H w) := by
  have hm : @Measurable Ω Ω m H id := measurable_id'' hh
  have g := @run Ω H id hm MeasurableSpace.comap_id
  have res := ae_of_ae_map (mα := m) (mβ := H) (μ := μ) (f := id) ⟨id,hm,EventuallyEq.rfl⟩ g
  filter_upwards [res] with w hw
  rw [condExpKernel_apply_eq_condDistrib, inf_of_le_left hh]
  simp only [condDistrib]
  exact hw

private theorem obs_array {Ω I Y : Type} [MeasurableSpace Y] (f : Ω → I → Y) :
    obs f = ⨆ i, obs (fun w => f w i) := by
  have a : Measurable[obs f] f := Measurable.of_comap_le le_rfl
  have b : Measurable[⨆ i, obs (fun w => f w i)] f := by
    letI : MeasurableSpace Ω := ⨆ i, obs (fun w => f w i)
    apply measurable_pi_lambda
    exact fun i => Measurable.of_comap_le (le_iSup (fun j => obs (fun w => f w j)) i)
  exact le_antisymm b.comap_le (iSup_le fun i => ((measurable_pi_apply i).comp a).comap_le)

variable {M : Type} {S : Scheme} {D : Layout S M} (a : Axis D) (X : Obj D) (n : ℕ)

abbrev Value (A R : Finset M) := A → R → (X.val.base.L n).X
abbrev FullRows (A : Finset M) := A → (X.val.base.L (n+1)).X

def fullRows (A : Finset M) : (X.val.base.L (n+2)).X → FullRows X n A :=
  fun w i => a.row X (n+1) i w

def restrictRows (A R : Finset M) : FullRows X n A → Value X n A R :=
  fun h i j => X.val.base.face (D.last n j) (h i)

def packed (A R : Finset M) : (X.val.base.L (n+2)).X → Value X n A R :=
  restrictRows X n A R ∘ a.fullRows X n A

theorem fullRows_meas (A : Finset M) : Measurable (a.fullRows X n A) :=
  measurable_pi_lambda _ fun _ => (X.val.base.preserve _).measurable

theorem restrictRows_meas (A R : Finset M) : Measurable (restrictRows X n A R) :=
  measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun _ =>
    (X.val.base.preserve _).measurable.comp (measurable_pi_apply i)

theorem packed_meas (A R : Finset M) : Measurable (a.packed X n A R) :=
  (restrictRows_meas X n A R).comp (a.fullRows_meas X n A)

theorem packed_obs (A R : Finset M) : obs (a.packed X n A R) = a.entry X n A R := by
  rw [obs_array]
  unfold entry
  apply iSup_congr
  intro i
  rw [obs_array]
  apply iSup_congr
  intro j
  rw [MeasurableSpace.comap_comp]
  rfl


variable (P A B R L N : Finset M)

/-- Outside tuple in appendix order up to permutation, retaining the
upper left corner even when it is redundant. -/
abbrev Outside := ((Value X n A R × Value X n B R) ×
    (Value X n P L × Value X n P N)) × Value X n P R

def front : (X.val.base.L (n+2)).X → Outside X n P A B R L N :=
  fun w => (((a.packed X n A R w,a.packed X n B R w),
    (a.packed X n P L w,a.packed X n P N w)),a.packed X n P R w)

theorem front_meas : Measurable (a.front X n P A B R L N) :=
  (((a.packed_meas X n A R).prodMk (a.packed_meas X n B R)).prodMk
    ((a.packed_meas X n P L).prodMk (a.packed_meas X n P N))).prodMk (a.packed_meas X n P R)

theorem front_obs : obs (a.front X n P A B R L N) ≤ a.exterior X n P R := by
  unfold front
  simp only [obs_pair,packed_obs]
  refine sup_le (sup_le (sup_le ?_ ?_) (sup_le ?_ ?_)) ?_
  · exact (a.entry_column X n A R).trans le_sup_right
  · exact (a.entry_column X n B R).trans le_sup_right
  · exact (a.entry_row X n P L).trans (le_sup_right.trans le_sup_left)
  · exact (a.entry_row X n P N).trans (le_sup_right.trans le_sup_left)
  · exact (a.entry_column X n P R).trans le_sup_right

/-- The concrete coordinate statement on a measure on the level. -/
def CanonicalSquare (ρ : Measure (X.val.base.L (n+2)).X) : Prop :=
  OperatorSquare ρ (a.front X n P A B R L N) (fun f => f.1.1.1) (fun f => f.1.1.2)
    (fun f => f.1.2.1) (fun f => f.1.2.2) (a.packed X n A L) (a.packed X n A N)
    (a.packed X n B L) (a.packed X n B N)

/-- There are no hypotheses on conditional laws, labelled codings or
square geometry beyond the two proper group splits. -/
theorem canonical_square (sat : Saturated D X) (closed : a.ClosedTests)
    (rows : Groups D.support P A B) (cols : Groups D.support R L N) :
    ∀ᵐ w ∂(X.val.base.L (n+2)).μ,
      a.CanonicalSquare X n P A B R L N
        (condExpKernel (X.val.base.L (n+2)).μ (X.val.base.L (n+2)).H w) := by
  letI : Nonempty (X.val.base.L (n+2)).X := by
    obtain ⟨w,_⟩ := (ae_of_all (X.val.base.L (n+2)).μ fun _ => trivial).exists
    exact ⟨w⟩
  letI : Nonempty (X.val.base.L n).X := by
    obtain ⟨w,_⟩ := (ae_of_all (X.val.base.L n).μ fun _ => trivial).exists
    exact ⟨w⟩
  apply condition_field (X.val.base.L (n+2)).sub
  intro Q mQ q hq full
  have hr : obs (a.fullRows X n P) = block (a.slice X (n+1)) P := by
    rw [obs_array]
    rfl
  exact fixed_grouped_square (a := a) (X := X) (n := n) sat closed rows cols hq
    (a.front_meas X n P A B R L N) measurable_fst.fst.fst measurable_fst.fst.snd
    measurable_fst.snd.fst measurable_fst.snd.snd (a.packed_meas X n A L)
    (a.packed_meas X n A N) (a.packed_meas X n B L) (a.packed_meas X n B N)
    (a.fullRows_meas X n P) (restrictRows_meas X n P R) full
    (a.front_obs X n P A B R L N) hr (a.packed_obs X n P R) (a.packed_obs X n A R)
    (a.packed_obs X n B R) (a.packed_obs X n P L) (a.packed_obs X n P N)
    (a.packed_obs X n A L) (a.packed_obs X n A N) (a.packed_obs X n B L)
    (a.packed_obs X n B N)

end Dynamics.JointRotation.Join.Saturation.Inverse.Ordered.Axis
