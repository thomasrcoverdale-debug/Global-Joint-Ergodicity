import Dynamics.FourthCondition

/-! The canonical cell kernel computes conditional expectations. Testing
an observable on all inverse images determines its average on almost
every cell. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join

variable {Ω Q : Type} [MeasurableSpace Ω] [MeasurableSpace Q]
  [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace Q]
  {γ : Measure Ω} [IsProbabilityMeasure γ] {p : Ω → Q} {f : Ω → ℂ}

theorem cells.expect (hp : Measurable p) (hf : BM f) :
    (fun w => ∫ z, f z ∂cells γ p (p w)) =ᵐ[γ] γ[f|MeasurableSpace.comap p inferInstance] := by
  let F := fun q => ∫ z, f z ∂cells γ p q
  have mF : Measurable F := (hf.1.stronglyMeasurable.integral_kernel (κ := cells γ p)).measurable
  have ip : Integrable (F ∘ p) γ :=
    (integrable_map_measure mF.aestronglyMeasurable hp.aemeasurable).mp
      (fibre_integrable (cells.mixture hp) hf.int)
  have mp : Measurable[MeasurableSpace.comap p inferInstance] p := Measurable.of_comap_le le_rfl
  refine ae_eq_condExp_of_forall_setIntegral_eq hp.comap_le hf.int
    (fun _ _ _ => ip.integrableOn) ?_ (mF.comp mp).aestronglyMeasurable
  rintro _ ⟨a,ha,rfl⟩ _
  change (∫ w in p ⁻¹' a, F (p w) ∂γ) = _
  rw [← setIntegral_map ha mF.aestronglyMeasurable hp.aemeasurable,← integral_indicator ha,
    ← integral_indicator (hp ha),fibre_integral (cells.mixture hp) (hf.int.indicator (hp ha))]
  apply integral_congr_ae
  filter_upwards [cells.read (η := γ) hp] with q hq
  by_cases h : q ∈ a
  · rw [Set.indicator_of_mem h]
    apply integral_congr_ae
    filter_upwards [hq] with z hz
    exact (Set.indicator_of_mem (show z ∈ p ⁻¹' a by simpa only [Set.mem_preimage,hz] using h) f).symm
  · rw [Set.indicator_of_not_mem h]
    symm
    apply integral_eq_zero_of_ae
    filter_upwards [hq] with z hz
    exact Set.indicator_of_not_mem (show z ∉ p ⁻¹' a by simpa only [Set.mem_preimage,hz] using h) f

theorem cells.test (hp : Measurable p) {g : Q → ℂ} (hg : BM g) (hf : BM f)
    (ht : ∀ a, MeasurableSet a → (∫ w in p ⁻¹' a, f w ∂γ) = ∫ w in p ⁻¹' a, g (p w) ∂γ) :
    ∀ᵐ q ∂γ.map p, (∫ z, f z ∂cells γ p q) = g q := by
  have mF := (hf.1.stronglyMeasurable.integral_kernel (κ := cells γ p)).measurable
  apply (ae_map_iff hp.aemeasurable (measurableSet_eq_fun mF hg.1)).mpr
  refine (cells.expect hp hf).trans (EventuallyEq.symm ?_)
  have ip : Integrable (g ∘ p) γ := by
    obtain ⟨mg,C,hC,hb⟩ := hg
    exact BM.int ⟨mg.comp hp,C,hC,fun w => hb (p w)⟩
  have mp : Measurable[MeasurableSpace.comap p inferInstance] p := Measurable.of_comap_le le_rfl
  refine ae_eq_condExp_of_forall_setIntegral_eq hp.comap_le hf.int
    (fun _ _ _ => ip.integrableOn) ?_ (hg.1.comp mp).aestronglyMeasurable
  rintro _ ⟨a,ha,rfl⟩ _
  exact (ht a ha).symm

end Dynamics.JointRotation.Join
