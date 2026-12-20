import Dynamics.PlusPositive

/-! # Positive local occurrence forces positive global profile mass

Condition on the global first. Its local marginal is fixed, so a null
vertical section cannot contribute to a true occurrence. Return to the
disintegration over the local parameter only after this step. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Profiles

theorem profile_mass {U Q : Type} [MeasurableSpace U] [MeasurableSpace Q]
    {ν : Measure U} {ρ : Measure Q} [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    {K : Kernel U Q} {π : Kernel Q Q} [IsMarkovKernel K] [IsMarkovKernel π]
    {e : Q → U} {H : U → Set Q} {W : Set Q}
    (me : Measurable e) (he : MeasurableSet {z : U × Q | z.2 ∈ H z.1})
    (mw : MeasurableSet W) (mix : ρ = K ∘ₘ ν)
    (read : ∀ᵐ t ∂ν, ∀ᵐ q ∂K t, e q = t)
    (glob : ρ = π ∘ₘ ρ) (side : ∀ᵐ b ∂ρ, MeasurePreserving e (π b) ν)
    (hit : ∀ᵐ b ∂ρ, ∀ᵐ q ∂π b, q ∈ W → b ∈ H (e q)) :
    ∀ᵐ t ∂ν, 0 < K t W → 0 < ρ (H t) := by
  have mh : Measurable (fun t => ρ (H t)) := measurable_measure_prodMk_left (ν := ρ) he
  have pos : MeasurableSet {t | 0 < ρ (H t)} := measurableSet_lt measurable_const mh
  have sec : ∀ᵐ b ∂ρ, ∀ᵐ t ∂ν, b ∈ H t → 0 < ρ (H t) := by
    apply (Measure.ae_ae_comm (p := fun t b => b ∈ H t → 0 < ρ (H t)) ?_).mp
    · filter_upwards with t
      by_cases hm : 0 < ρ (H t)
      · exact ae_of_all _ fun _ _ => hm
      have hn : ∀ᵐ b ∂ρ, b ∉ H t := by simpa [ae_iff] using (nonpos_iff_eq_zero.mp (not_lt.mp hm))
      exact hn.mono fun _ h no => (h no).elim
    · simp only [imp_iff_not_or]
      exact he.compl.union (measurable_fst pos)
  have good : ∀ᵐ q ∂π ∘ₘ ρ, q ∈ W → 0 < ρ (H (e q)) := by
    rw [Measure.comp_eq_comp_const_apply]
    have mm : MeasurableSet {q | q ∈ W → 0 < ρ (H (e q))} := by
      simp only [imp_iff_not_or]
      exact mw.compl.union (me pos)
    apply Kernel.ae_comp_of_ae_ae mm
    filter_upwards [side,sec,hit] with b hb hs he'
    filter_upwards [hb.quasiMeasurePreserving.ae hs,he'] with q hq ho hW
    exact hq (ho hW)
  have localGood : ∀ᵐ q ∂K ∘ₘ ν, q ∈ W → 0 < ρ (H (e q)) := by
    rw [← glob] at good
    rw [← mix]
    exact good
  filter_upwards [read,Measure.ae_ae_of_ae_comp localGood] with t ht hg hm
  obtain ⟨q,hq,eq,h⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hm.ne'
    (ae_restrict_of_ae (ht.and hg))
  exact eq ▸ h hq

end Dynamics.JointRotation.Join.Profiles
