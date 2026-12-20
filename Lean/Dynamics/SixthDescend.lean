import Dynamics.FourthEnumerate
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-! # A code shared on two independent draws is a local code
The domain may cover only a portion of the conditional parameter law.
Positive occurrence is retained when choosing the measurable version. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.LocalChart
set_option maxHeartbeats 1200000
local notation "C" => (ℕ → ℕ)
variable {T Q : Type} [MeasurableSpace T] [StandardBorelSpace T]
    [MeasurableSpace Q]
    {ν : Measure T} {k : Kernel T Q} [IsMarkovKernel k]
    {c : Q → C} {E : Set Q}

theorem descend (hc : Measurable c) (he : MeasurableSet E)
    (same : ∀ᵐ t ∂ν, ∀ᵐ p ∂k t, ∀ᵐ q ∂k t, p ∈ E → q ∈ E → c p = c q) :
    ∃ b : T → C, Measurable b ∧ ∀ᵐ t ∂ν, ∀ᵐ p ∂k t, p ∈ E → 0 < k t E ∧ b t = c p := by
  let R := fun (_ : Unit) (t : T) (v : C) => 0 < k t E ∧ ∀ᵐ p ∂k t, p ∈ E → v = c p
  have m : ∀ n, MeasurableSet {z : T × C | R n z.1 z.2} := by
    intro n
    let A := {z : (T × C) × Q | z.2 ∈ E ∧ z.1.2 ≠ c z.2}
    have me : MeasurableSet {z : (T × C) × Q | z.1.2 = c z.2} := by
      simp only [funext_iff,Set.setOf_forall]
      exact MeasurableSet.iInter fun i => measurableSet_eq_fun_of_countable
        ((measurable_pi_apply i).comp measurable_fst.snd)
        ((measurable_pi_apply i).comp (hc.comp measurable_snd))
    have ma : MeasurableSet A := (measurable_snd he).inter me.compl
    have mp := Kernel.measurable_kernel_prodMk_left
      (κ := k.comap (Prod.fst : T × C → T) measurable_fst) ma
    have eq : {z : T × C | R n z.1 z.2} =
        {z : T × C | 0 < k z.1 E} ∩ {z : T × C | k z.1 (Prod.mk z ⁻¹' A) = 0} := by
      ext z
      simp only [R,Set.mem_setOf_eq,Set.mem_inter_iff,ae_iff,_root_.not_imp,A,Set.preimage_setOf_eq]
    rw [eq]
    exact (measurableSet_lt measurable_const ((k.measurable_coe he).comp measurable_fst)).inter
      (mp (measurableSet_singleton 0))
  have u : ∀ᵐ t ∂ν, ∀ n a b, R n t a → R n t b → a = b := by
    refine ae_of_all _ fun t n a b ha hb => ?_
    apply Classical.byContradiction
    intro hn
    have z : ∀ᵐ p ∂k t, p ∉ E := by
      filter_upwards [ha.2,hb.2] with p ea eb hp
      exact hn ((ea hp).trans (eb hp).symm)
    exact ha.1.ne' (by simpa only [ae_iff,not_not,Set.setOf_mem_eq] using z)
  obtain ⟨b,mb,hb⟩ := ae_select_unique R m u
  refine ⟨b (),mb (),?_⟩
  filter_upwards [same,hb] with t ht bt
  by_cases h : k t E = 0
  · have hz : ∀ᵐ p ∂k t, p ∉ E := by simpa only [ae_iff,not_not,Set.setOf_mem_eq] using h
    exact hz.mono fun _ hp e => (hp e).elim
  · have pos := pos_iff_ne_zero.mpr h
    filter_upwards [ht] with p hp ep
    exact ⟨pos,bt () (c p) ⟨pos,hp.mono fun _ eq => eq ep⟩⟩

end Dynamics.JointRotation.Join.LocalChart
