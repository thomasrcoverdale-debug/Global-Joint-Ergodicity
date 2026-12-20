import Mathlib.Probability.Kernel.Condexp
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-! Relative independent square over an arbitrary subfield. The kernel
conditions the second state on the first state's subfield. The first
state itself retains the full original sigma algebra. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Saturation.Inverse.Relative

variable {Ω : Type} {Q : MeasurableSpace Ω} [m : MeasurableSpace Ω] [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Both coordinates are measured in the original sigma algebra. -/
def square (μ : Measure Ω) [IsProbabilityMeasure μ] :
    MeasurableSpace Ω → Measure (Ω × Ω) := fun q =>
  μ ⊗ₘ (@Kernel.comap Ω Ω (q ⊓ m) m Ω m (condExpKernel (mΩ := m) μ (q ⊓ m)) id (measurable_id'' inf_le_right))

theorem square_eq (hQ : Q ≤ m) :
    square μ Q = μ ⊗ₘ (condExpKernel μ Q).comap id (measurable_id'' hQ) := by
  have h : (⟨Q ⊓ m, (inf_le_right : Q ⊓ m ≤ m)⟩ : Set.Iic m) = ⟨Q,hQ⟩ :=
    Subtype.ext (inf_of_le_left hQ)
  exact congrArg (fun q : Set.Iic m =>
    μ ⊗ₘ (condExpKernel μ q.1).comap id (measurable_id'' q.2)) h

instance instProbabilitySquare : IsProbabilityMeasure (square μ Q) := by
  unfold square
  infer_instance

theorem square_prob (_hQ : Q ≤ m) : IsProbabilityMeasure (square μ Q) :=
  inferInstance

theorem square_fst (hQ : Q ≤ m) : MeasurePreserving Prod.fst (square μ Q) μ := by
  rw [square_eq hQ]
  exact ⟨measurable_fst, Measure.fst_compProd _ _⟩

theorem square_snd (hQ : Q ≤ m) : MeasurePreserving Prod.snd (square μ Q) μ := by
  rw [square_eq hQ]
  refine ⟨measurable_snd, (Measure.snd_compProd _ _).trans ?_⟩
  refine Eq.trans ?_ (condExpKernel_comp_trim hQ)
  ext s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _),
    Measure.bind_apply hs (Kernel.aemeasurable _),
    lintegral_trim hQ (measurable_condExpKernel hs)]
  rfl

theorem square_mixed (hQ : Q ≤ m) {f g : Ω → ℝ} (hg : Integrable g μ)
    (hprod : Integrable (fun z : Ω × Ω => f z.1 * g z.2) (square μ Q)) :
    (∫ z : Ω × Ω, f z.1 * g z.2 ∂square μ Q) = ∫ x, f x * μ[g|Q] x ∂μ := by
  rw [square_eq hQ] at hprod ⊢
  rw [Measure.integral_compProd hprod]
  apply integral_congr_ae
  filter_upwards [condExp_ae_eq_integral_condExpKernel hQ hg] with x hx
  simp only [integral_const_mul, hx, Kernel.comap_apply, id_eq]

theorem square_integral (hQ : Q ≤ m) {f : Ω → ℝ} (hf : Integrable f μ)
    (hprod : Integrable (fun z : Ω × Ω => f z.1 * f z.2) (square μ Q)) :
    (∫ z : Ω × Ω, f z.1 * f z.2 ∂square μ Q) = ∫ x, (μ[f|Q] x)^2 ∂μ := by
  rw [square_mixed hQ hf hprod]
  have hi : Integrable (f * μ[f|Q]) μ := by
    rw [square_eq hQ] at hprod
    refine ((Measure.integrable_compProd_iff hprod.1).mp hprod).2.mono
      (hf.1.mul integrable_condExp.1) ?_
    filter_upwards [condExp_ae_eq_integral_condExpKernel hQ hf] with x hx
    simp only [Pi.mul_apply, hx, Kernel.comap_apply, id_eq]
    rw [← integral_const_mul]
    exact (norm_integral_le_integral_norm _).trans (le_abs_self _)
  change (∫ x, (f * μ[f|Q]) x ∂μ) = _
  rw [← integral_condExp (f := f * μ[f|Q]) hQ]
  refine integral_congr_ae ?_
  filter_upwards [condExp_mul_of_stronglyMeasurable_right stronglyMeasurable_condExp hi hf]
    with x hx
  rw [hx, Pi.mul_apply, pow_two]

omit [StandardBorelSpace Ω] in
/-- Conditional expectation commutes with a map preserving the field in both directions. -/
theorem cond_rotate (hQ : Q ≤ m) (T : Ω ≃ᵐ Ω)
    (ht : MeasurePreserving T μ μ) (hm : Measurable[Q,Q] T)
    (hm' : Measurable[Q,Q] T.symm) {f : Ω → ℝ} (hf : Integrable f μ) :
    (μ[f|Q] ∘ T) =ᵐ[μ] μ[f ∘ T|Q] := by
  refine ae_eq_condExp_of_forall_setIntegral_eq hQ
    ((ht.integrable_comp_emb T.measurableEmbedding).mpr hf)
    (fun _ _ _ => ((ht.integrable_comp_emb T.measurableEmbedding).mpr
      integrable_condExp).integrableOn) ?_
    ((stronglyMeasurable_condExp.comp_measurable hm).aestronglyMeasurable)
  intro s hs _
  have him : MeasurableSet[Q] (T '' s) := by
    rw [show T '' s = T.symm ⁻¹' s by
      ext x
      constructor
      · rintro ⟨y,hy,rfl⟩
        simpa only [mem_preimage, T.symm_apply_apply] using hy
      · intro hx
        exact ⟨T.symm x,hx,T.apply_symm_apply _⟩]
    exact hm' hs
  exact (ht.setIntegral_image_emb T.measurableEmbedding μ[f|Q] s).symm.trans
    ((setIntegral_condExp hQ hf him).trans
      (ht.setIntegral_image_emb T.measurableEmbedding f s))

/-- A rectangle formula testing first-coordinate events against the
conditional probability of the second-coordinate event. -/
theorem square_rect (hQ : Q ≤ m) {s t : Set Ω} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    (square μ Q).real (s ×ˢ t) = ∫ x in s, μ[t.indicator (1 : Ω → ℝ)|Q] x ∂μ := by
  have eq : (fun z : Ω × Ω => s.indicator (1 : Ω → ℝ) z.1 *
      t.indicator (1 : Ω → ℝ) z.2) = (s ×ˢ t).indicator 1 := by
    ext z
    by_cases h : z.1 ∈ s <;> by_cases k : z.2 ∈ t <;> simp [h,k, Set.indicator]
  have hprod : Integrable (fun z : Ω × Ω => s.indicator (1 : Ω → ℝ) z.1 *
      t.indicator (1 : Ω → ℝ) z.2) (square μ Q) := by
    rw [eq]
    exact (integrable_const (1 : ℝ)).indicator (hs.prod ht)
  rw [← integral_indicator_one (hs.prod ht), ← eq,
    square_mixed (f := s.indicator 1) (g := t.indicator 1) hQ
      ((integrable_const (1 : ℝ)).indicator ht) hprod,
    ← integral_indicator hs]
  exact integral_congr_ae <| Eventually.of_forall fun x => by
    by_cases h : x ∈ s <;> simp [h]

/-- Invariance of the relatively independent square under the diagonal action. -/
theorem square_pres (hQ : Q ≤ m) (T : Ω ≃ᵐ Ω) (ht : MeasurePreserving T μ μ)
    (hm : Measurable[Q,Q] T) (hm' : Measurable[Q,Q] T.symm) :
    MeasurePreserving (Prod.map T T) (square μ Q) (square μ Q) := by
  have hd : Measurable (Prod.map T T) :=
    (T.measurable.comp measurable_fst).prodMk (T.measurable.comp measurable_snd)
  refine ⟨hd, Measure.ext_of_generateFrom_of_iUnion _ (fun _ => univ)
    generateFrom_prod.symm isPiSystem_prod ?_ ?_ (fun _ => measure_ne_top _ _) ?_⟩
  · ext x
    exact ⟨fun _ => mem_univ _, fun _ => mem_iUnion.mpr ⟨0,mem_univ _⟩⟩
  · intro n
    exact ⟨univ, MeasurableSet.univ, univ, MeasurableSet.univ, by simp⟩
  · rintro _ ⟨s,hs,t,hb,rfl⟩
    have hs' : MeasurableSet s := hs
    have hb' : MeasurableSet t := hb
    rw [Measure.map_apply hd (hs'.prod hb'), preimage_prod_map_prod]
    apply (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).mp
    rw [square_rect hQ (T.measurable hs') (T.measurable hb'), square_rect hQ hs' hb']
    refine Eq.trans ?_ (ht.setIntegral_preimage_emb T.measurableEmbedding _ s)
    have he : (T ⁻¹' t).indicator (1 : Ω → ℝ) = t.indicator (1 : Ω → ℝ) ∘ T :=
      funext fun x => Set.indicator_comp_right (x := x) (s := t) (g := (1 : Ω → ℝ)) T
    rw [he]
    exact integral_congr_ae (ae_restrict_of_ae (cond_rotate hQ T ht hm hm'
      ((integrable_const (1 : ℝ)).indicator hb')).symm)

end Dynamics.JointRotation.Join.Saturation.Inverse.Relative
