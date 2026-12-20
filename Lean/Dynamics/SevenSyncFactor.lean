import Dynamics.SevenLiftTarget

/-! # Pointwise factorization of the selected edge through the row code

The measurable selector uses its default even on exceptional tuples.
Consequently the factorization applies to laws conditioned in any
subsequent manner.
-/
open MeasureTheory ProbabilityTheory Set
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Profiles
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 2100

private theorem exact_code {J Y I : Type} [MeasurableSpace J] [MeasurableSpace Y] [Fintype I]
    {ξ : J → Measure (I → Y)} [∀ q, IsProbabilityMeasure (ξ q)] (mx : Measurable ξ)
    {w : I → Y → ℂ} (mw : ∀ i, Measurable (w i)) (uw : ∀ i x, ‖w i x‖ = 1) :
    MeasurableSet {q | ExactProduct (ξ q) w} := by
  let k : Kernel J (I → Y) := ⟨ξ,mx⟩
  letI : IsMarkovKernel k := ⟨fun q => (inferInstance : IsProbabilityMeasure (ξ q))⟩
  exact exactProduct_meas k (v := fun _ => w) (fun i => (mw i).comp measurable_snd) (fun _ => uw)

variable {U Q Y I N Z : Type} [MeasurableSpace U] [MeasurableSpace Q]
  [MeasurableSpace Y] [MeasurableSpace Z] [Fintype I]
  {ν : Measure U} {ρ : Measure Q} {κ : Kernel U Y}
  {ξ : Kernel Q (I → Y)} [IsMarkovKernel ξ] {e : I → Q → U} {K : I → Kernel U Q}
  {π : Kernel Q Q} {L : N → Y → ℂ} {D : N → Set U}
  {W : I → N → Set Q} {E : N → I → U → Set Q}
  [Countable N] [MeasurableSpace (Option N)] [SFinite ρ]
  {A : Set Q} (h : FixedBase ν ρ κ ξ e K π L D W E)
  (C : Q → Z) (me : ∀ i, Measurable[MeasurableSpace.comap C inferInstance] (e i))
  (mx : Measurable[MeasurableSpace.comap C inferInstance] ⇑ξ) (ha : MeasurableSet A)

include h me mx ha

theorem FixedBase.selection_read (i : I) (n : Option N) :
    Measurable[MeasurableSpace.comap C inferInstance] (selection ρ ξ e L D E A i n) := by
  have ms (l) : Measurable (symbol L l) := by
    cases l with
    | none => exact measurable_const
    | some a => exact (h.orth.bm i (some a)).1
  have us (l) (y) : ‖symbol L l y‖ = 1 := by
    cases l with
    | none => exact norm_one
    | some a => exact h.unit a y
  letI : ∀ q : Q, IsProbabilityMeasure (ξ q) := fun q => inferInstance
  refine @measurable_pick Q (I → Option N) (MeasurableSpace.comap C inferInstance) _ _
    (fun q w => w i = n ∧ Assignment ρ L D E A (fun j => e j q) (ξ q) w) ?_ (fun _ => none)
  intro w
  by_cases hw : w i = n
  · simp only [hw,true_and,Assignment,setOf_and]
    refine MeasurableSet.inter ?_ (@exact_code Q Y I (MeasurableSpace.comap C inferInstance) _ _ ξ _ mx (fun j => symbol L (w j))
      (fun _ => ms _) (fun _ => us _))
    rw [setOf_forall]
    exact MeasurableSet.iInter fun j =>
      (eligible_measurable (ρ := ρ) h.sets h.dom ha (w j)).preimage (me j)
  · simp [hw]

theorem FixedBase.target_factor [MeasurableSingletonClass (Option N)]
    [StandardBorelSpace U] [Nonempty U] (i j : I) :
    ∃ F : Z × Option N → U × Option N, Measurable F ∧
      ∀ q n, target ρ ξ e L D E A i j (q,n) = F (C q,n) := by
  have read (n : Option N) : Measurable[MeasurableSpace.comap C inferInstance]
      (fun q => target ρ ξ e L D E A i j (q,n)) :=
    (me j).prodMk ((measurable_pi_apply j).comp (h.selection_read C me mx ha i n))
  choose f mf ef using fun n => Measurable.exists_eq_measurable_comp (f := C) (read n)
  exact ⟨fun z => f z.2 z.1,measurable_from_prod_countable mf,fun q n => congrFun (ef n) q⟩

end Dynamics.JointRotation.Join.Profiles
