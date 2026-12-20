import Mathlib.Probability.Kernel.Condexp

/-! # Binary conditional probabilities recover actual events -/
open MeasureTheory ProbabilityTheory Filter
open scoped Classical
namespace Dynamics.JointRotation.Join

theorem conditional_binary {X : Type} {H : MeasurableSpace X} [m : MeasurableSpace X] [StandardBorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] (le : H ≤ m)
    {E : Set X} (me : MeasurableSet E) :
    ∀ᵐ x ∂μ, let p := condExpKernel μ H x E;
             (p = 0 ∨ p = 1) → (x ∈ E ↔ p = 1) := by
  have pos {F : Set X} (mf : MeasurableSet F) :
      ∀ᵐ x ∂μ, x ∈ F → 0 < condExpKernel μ H x F := by
    let P (t : X × X) := t.2 ∈ F → 0 < condExpKernel μ H t.1 F
    have mp : MeasurableSet[H.prod m] {t | P t} := by
      have fst := ((condExpKernel μ H).measurable_coe mf).comp (@measurable_fst X X H m)
      have snd := @measurable_snd X X H m _ mf
      have e : {t | P t} = {t : X × X | t.2 ∈ F}ᶜ ∪
          {t : X × X | 0 < condExpKernel μ H t.1 F} := by
        ext t
        simp [P,imp_iff_not_or]
      rw [e]
      exact snd.compl.union (measurableSet_lt measurable_const fst)
    have hp : ∀ᵐ t ∂(μ.trim le) ⊗ₘ condExpKernel μ H, P t := by
      refine Measure.ae_compProd_of_ae_ae mp (ae_of_all _ fun x => ?_)
      by_cases z : condExpKernel μ H x F = 0
      · exact (measure_zero_iff_ae_nmem.mp z).mono fun _ h h' => (h h').elim
      · exact ae_of_all _ fun _ _ => pos_iff_ne_zero.mpr z
    rw [compProd_trim_condExpKernel le] at hp
    have diag : @Measurable X (X × X) m (H.prod m) (fun x => (id x,id x)) :=
      (measurable_id'' le).prodMk measurable_id
    exact (ae_map_iff (mβ := H.prod m) (p := P) (μ := μ)
      (f := fun x => (id x,id x)) ⟨_,diag,EventuallyEq.rfl⟩ mp).mp hp
  filter_upwards [pos me,pos me.compl] with x hit miss
  intro p h
  constructor
  · intro hx
    exact h.resolve_left (ne_of_gt (hit hx))
  · intro one
    by_contra hx
    exact (ne_of_gt (miss hx)) ((prob_compl_eq_zero_iff me).mpr one)

end Dynamics.JointRotation.Join
