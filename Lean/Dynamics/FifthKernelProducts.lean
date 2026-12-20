import Dynamics.FifthKernelMarked

/-! The relative square is the mixture of independent pairs of
conditional draws over the base. Consequently an arbitrary bounded
centered scalar observable has the required pointwise decay on almost
every conditional product, with one exceptional set for the observable. -/
open MeasureTheory Filter Topology ProbabilityTheory Set
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Saturation.Inverse.Relative

variable {Ω : Type} {Q R : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem square_rect_product (hQ : Q ≤ m) {s t : Set Ω} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    (square μ Q).real (s ×ˢ t) = ∫ x, (condExpKernel μ Q x).real s *
      (condExpKernel μ Q x).real t ∂μ := by
  let f := s.indicator (1 : Ω → ℝ)
  let g := t.indicator (1 : Ω → ℝ)
  have hi : Integrable f μ := (integrable_const (1 : ℝ)).indicator hs
  have ip : Integrable (f * μ[g|Q]) μ := (integrable_condExp (m := Q) (μ := μ) (f := g)).bdd_mul
    hi.1 ⟨1,fun x => (norm_indicator_le_norm_self (fun _ => (1:ℝ)) x).trans norm_one.le⟩
  have he : s.indicator μ[g|Q] = f * μ[g|Q] := by
    ext x
    by_cases h : x ∈ s <;> simp [f,h]
  rw [square_rect hQ hs ht, ← integral_indicator hs, he,
    ← integral_condExp (f := f * μ[g|Q]) hQ]
  refine integral_congr_ae ?_
  filter_upwards [condExp_mul_of_stronglyMeasurable_right stronglyMeasurable_condExp ip hi,
    condExpKernel_ae_eq_condExp (μ := μ) hQ hs,condExpKernel_ae_eq_condExp (μ := μ) hQ ht]
    with x hx h1 h2
  exact hx.trans (congrArg₂ (· * ·) h1.symm h2.symm)

theorem square_independent (hQ : Q ≤ m) :
    square μ Q = ((condExpKernel μ Q) ×ₖ (condExpKernel μ Q)) ∘ₘ μ.trim hQ := by
  let k := condExpKernel μ Q
  refine Measure.ext_of_generateFrom_of_iUnion _ (fun _ => univ)
    generateFrom_prod.symm isPiSystem_prod ?_ ?_ (fun _ => measure_ne_top _ _) ?_
  · ext x
    exact ⟨fun _ => mem_univ _, fun _ => mem_iUnion.mpr ⟨0,mem_univ _⟩⟩
  · intro n
    exact ⟨univ, MeasurableSet.univ, univ, MeasurableSet.univ, by simp⟩
  · rintro _ ⟨s,hs,t,ht,rfl⟩
    have hs' : MeasurableSet s := hs
    have ht' : MeasurableSet t := ht
    apply (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).mp
    rw [square_rect_product hQ hs' ht', measureReal_def,
      Measure.bind_apply (hs'.prod ht') (Kernel.aemeasurable _)]
    have hm := (k ×ₖ k).measurable_coe (hs'.prod ht')
    rw [lintegral_trim hQ hm, ← integral_toReal (hm.mono hQ le_rfl).aemeasurable
      (ae_of_all _ fun x => measure_lt_top _ _)]
    simp only [Kernel.prod_apply, Measure.prod_prod, ENNReal.toReal_mul, measureReal_def,k]

theorem square_fibres (hQ : Q ≤ m) {P : Ω × Ω → Prop} (h : ∀ᵐ z ∂square μ Q, P z) :
    ∀ᵐ x ∂μ, ∀ᵐ z ∂(condExpKernel μ Q x).prod (condExpKernel μ Q x), P z := by
  rw [square_independent hQ] at h
  have e := Measure.ae_ae_of_ae_comp h
  simp only [Kernel.prod_apply] at e
  exact ae_of_ae_trim hQ e

/-- The pointwise premise used by the marked transport proof, on the
conditional distributions of the original system. -/
theorem WeakOver.marked_fibres (T : Ω ≃ᵐ Ω)
    (mix : WeakOver μ (fun n => T^[n]) R Q)
    (hQ : Q ≤ m) (hR : R ≤ m) (ht : MeasurePreserving T μ μ)
    (hm : Measurable[Q,Q] T) (hm' : Measurable[Q,Q] T.symm)
    {f : Ω → ℂ} (hf : Measurable[R] f) (bf : ∃ C : ℝ, ∀ᵐ x ∂μ, ‖f x‖ ≤ C)
    (cf : μ[f|Q] =ᵐ[μ] 0) :
    ∀ᵐ x ∂μ, ∀ᵐ z ∂(condExpKernel μ Q x).prod (condExpKernel μ Q x),
      Tendsto (fun N : ℕ => Dynamics.Joint.Strip.square (fun n y => f (T^[n] y)) N z)
        atTop (𝓝 0) :=
  square_fibres hQ (mix.square_marked hQ hR ht (square_pres hQ T ht hm hm') hf bf cf)

end Dynamics.JointRotation.Join.Saturation.Inverse.Relative
