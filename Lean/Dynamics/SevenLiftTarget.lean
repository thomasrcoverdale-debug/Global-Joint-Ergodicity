import Dynamics.SevenSyncRow
import Dynamics.FourthRelation

/-! # Measurable selection of the matching labels
A row has countably many candidate assignments. Select the unique one that
extends a prescribed source label, defaulting to the identity tuple outside
the uniqueness event. The test uses only measurable row data. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Profiles
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 2000

section
variable {P W : Type}

def uniquePick (R : P → W → Prop) (d : W) (p : P) : W :=
  if h : ∃! w, R p w then h.exists.choose else d

theorem pick_spec {R : P → W → Prop} (d : W) {p : P} (h : ∃! w, R p w) :
    R p (uniquePick R d p) := by
  rw [uniquePick,dif_pos h]
  exact h.exists.choose_spec

theorem measurable_pick [MeasurableSpace P] [MeasurableSpace W] [Countable W]
    (R : P → W → Prop) (mR : ∀ w, MeasurableSet {p | R p w}) (d : W) :
    Measurable (uniquePick R d) := by
  have det (w : W) : MeasurableSet {p | R p w ∧ ∀ y, R p y → y = w} := by
    refine (mR w).inter ?_
    change MeasurableSet {p | ∀ y, R p y → y = w}
    rw [setOf_forall]
    apply MeasurableSet.iInter
    intro y
    by_cases e : y = w
    · simp [e]
    · simpa [e,Set.compl_setOf] using (mR y).compl
  have un : MeasurableSet {p | ∃! w, R p w} := by
    unfold ExistsUnique
    rw [setOf_exists]
    exact MeasurableSet.iUnion det
  intro s _
  have eq : uniquePick R d ⁻¹' s =
      (⋃ w : s, {p | R p w.val ∧ ∀ y, R p y → y = w.val}) ∪
        {p | ¬ (∃! w, R p w) ∧ d ∈ s} := by
    ext p
    simp only [mem_preimage,mem_union,mem_iUnion,mem_setOf_eq]
    constructor
    · intro hp
      by_cases h : ∃! w, R p w
      · exact Or.inl ⟨⟨_,hp⟩,pick_spec d h,fun _ hy => h.unique hy (pick_spec d h)⟩
      · rw [uniquePick,dif_neg h] at hp
        exact Or.inr ⟨h,hp⟩
    · rintro (⟨w,hw,hw'⟩|⟨h,hs⟩)
      · have h : ∃! w, R p w := ⟨_,hw,hw'⟩
        rw [hw' _ (pick_spec d h)]
        exact w.property
      · rw [uniquePick,dif_neg h]
        exact hs
  rw [eq]
  refine (MeasurableSet.iUnion (fun w : s => det w.val)).union ?_
  by_cases e : d ∈ s
  · simpa [e,Set.compl_setOf] using un.compl
  · simp [e]

end

variable {U Q Y I N : Type} [MeasurableSpace U] [MeasurableSpace Q]
  [MeasurableSpace Y] [Fintype I]
  {ν : Measure U} {ρ : Measure Q} {κ : Kernel U Y}
  {ξ : Kernel Q (I → Y)} {e : I → Q → U} {K : I → Kernel U Q}
  {π : Kernel Q Q} {L : N → Y → ℂ} {D : N → Set U}
  {W : I → N → Set Q} {E : N → I → U → Set Q}
  {A : Set Q}

def domains (ρ : Measure Q) (D : N → Set U) (E : N → I → U → Set Q)
    (A : Set Q) (n : Option N) : Set U := {t | eligible ρ D E A t n}

def selection (ρ : Measure Q) (ξ : Kernel Q (I → Y)) (e : I → Q → U) (L : N → Y → ℂ)
    (D : N → Set U) (E : N → I → U → Set Q) (A : Set Q)
    (i : I) (n : Option N) : Q → I → Option N :=
  uniquePick (fun q w => w i = n ∧ Assignment ρ L D E A (fun j => e j q) (ξ q) w)
    (fun _ => none)

def target (ρ : Measure Q) (ξ : Kernel Q (I → Y)) (e : I → Q → U) (L : N → Y → ℂ)
    (D : N → Set U) (E : N → I → U → Set Q) (A : Set Q)
    (i j : I) (z : Q × Option N) : U × Option N :=
  (e j z.1, selection ρ ξ e L D E A i z.2 z.1 j)

variable [IsMarkovKernel ξ]

theorem MatchingRow.selected [IsMarkovKernel κ] {q : Q}
    (r : MatchingRow ρ κ L D E A (fun j => e j q) (ξ q)) (i : I)
    (n : Fibre ρ D E A (e i q)) :
    selection ρ ξ e L D E A i n.val q i = n.val ∧
      Assignment ρ L D E A (fun j => e j q) (ξ q) (selection ρ ξ e L D E A i n.val q) :=
  pick_spec (R := fun q w => w i = n.val ∧ Assignment ρ L D E A (fun j => e j q) (ξ q) w)
    (p := q) _ (r.complete i n)

variable [Countable N] [MeasurableSpace (Option N)] [SFinite ρ]

theorem FixedBase.selection_meas (h : FixedBase ν ρ κ ξ e K π L D W E)
    (ha : MeasurableSet A) (i : I) (n : Option N) :
    Measurable (selection ρ ξ e L D E A i n) := by
  have ms (l) : Measurable (symbol L l) := by
    cases l with
    | none => exact measurable_const
    | some a => exact (h.orth.bm i (some a)).1
  have us (l) (y) : ‖symbol L l y‖ = 1 := by
    cases l with
    | none => exact norm_one
    | some a => exact h.unit a y
  apply measurable_pick
  intro w
  by_cases hw : w i = n
  · simp only [hw,true_and,Assignment,setOf_and]
    refine MeasurableSet.inter ?_ (exactProduct_meas ξ (v := fun _ j => symbol L (w j))
      (fun j => (ms (w j)).comp measurable_snd) (fun _ j => us (w j)))
    rw [setOf_forall]
    exact MeasurableSet.iInter fun j =>
      (eligible_measurable (ρ := ρ) h.sets h.dom ha (w j)).preimage (h.meas j)
  · simp [hw]

theorem FixedBase.target_meas [MeasurableSingletonClass (Option N)]
    (h : FixedBase ν ρ κ ξ e K π L D W E) (ha : MeasurableSet A) (i j : I) :
    Measurable (target ρ ξ e L D E A i j) := by
  refine ((h.meas j).comp measurable_fst).prodMk ?_
  exact measurable_from_prod_countable fun n =>
    (measurable_pi_apply j).comp (h.selection_meas ha i n)

end Dynamics.JointRotation.Join.Profiles
