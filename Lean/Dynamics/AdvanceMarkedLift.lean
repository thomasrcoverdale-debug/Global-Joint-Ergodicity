import Dynamics.AdvanceMarkedReturn

/-!
The passage to (U). A family of approximations can be selected independently
of the layout. Only one-coordinate L¹ approximability is required. The test
and the admissible classes may be chosen after a supporting law is fixed.
-/

open Filter MeasureTheory Topology Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join

variable {A I K Y : Type} [Fintype I] [MeasurableSpace Y] {η : Measure Y}
  [IsProbabilityMeasure η] {q : ℕ → A → ℝ}

theorem positive_mean_norm (hq : ∀ n, prob (q n)) {z : A → ℂ}
    {C : ℝ} (hb : ∀ a, ‖z a‖ ≤ C) {δ : ℝ} (hδ : 0 < δ)
    (h : Joint.Strip.Positive (fun n => Joint.Strip.mass (q n) {a | δ < ‖z a‖})) :
    Joint.Strip.Positive (fun n => Joint.Strip.mean (q n) (fun a => ‖z a‖)) := by
  obtain ⟨c,hc,h⟩ := h
  refine ⟨δ*c,mul_pos hδ hc,h.mono fun n hn => (mul_le_mul_of_nonneg_left hn hδ.le).trans ?_⟩
  let S := {a | δ < ‖z a‖}
  let b := S.indicator (fun _ => (1:ℝ))
  have hs := (Joint.Strip.weighted (u := b) (hq n) fun a => by
    by_cases ha : a ∈ S <;> simp [b,ha]).1
  unfold Joint.Strip.mass Joint.Strip.mean
  rw [← tsum_mul_left]
  refine (hs.mul_left δ).tsum_le_tsum ?_ ((bounded_sum (hq n) hb).1.congr ?_)
  · intro a
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ ((hq n).1 a)
    by_cases ha : a ∈ S
    · simpa [b,ha] using (show δ < ‖z a‖ from ha).le
    simp [b,ha]
  · intro a
    simp [norm_mul,Complex.norm_real,Real.norm_of_nonneg ((hq n).1 a)]

private def translatedLaw {T : A → I → Y → Y}
    (hT : ∀ a i, MeasurePreserving (T a i) η η) (a : A) : ProbabilityMeasure (I → Y) :=
  ⟨η.map (fun y i => T a i y),isProbabilityMeasure_map
    (measurable_pi_lambda _ (fun i => (hT a i).measurable)).aemeasurable⟩

omit [Fintype I] in
private theorem translated_sides {T : A → I → Y → Y}
    (hT : ∀ a i, MeasurePreserving (T a i) η η) (a : A) :
    Sides η (translatedLaw hT a) := by
  intro i
  change (η.map (fun y i => T a i y)).map (fun y => y i) = η
  rw [Measure.map_map (measurable_pi_apply i)
    (measurable_pi_lambda _ (fun j => (hT a j).measurable))]
  exact (hT a i).map_eq

private theorem translated_tensor {T : A → I → Y → Y}
    (hT : ∀ a i, MeasurePreserving (T a i) η η) (a : A)
    {f : I → Y → ℂ} (hf : ∀ i, BM (f i)) :
    tensorValue f (translatedLaw hT a) = ∫ y, ∏ i, f i (T a i y) ∂η := by
  exact integral_map (measurable_pi_lambda _ (fun j => (hT a j).measurable)).aemeasurable
    (univ.measurable_prod fun i _ => (hf i).1.comp (measurable_pi_apply i)).aestronglyMeasurable

variable [MeasurableSpace K] [TopologicalSpace K] [TopologicalSpace.MetrizableSpace K]
  [BorelSpace K] [CompactSpace K] [SecondCountableTopology K] {m : Measure K}
  [IsProbabilityMeasure m] {u : Ultrafilter ℕ} {g : A → ProbabilityMeasure (I → K)}
  {k : ProbabilityMeasure (I → K)}

/-- The positive upper average in (U), for any admissible class Q in each
coordinate. The translation laws, projected observable and approximation
data are inputs. The fixed approximants and positive mass are conclusions. -/
theorem Occurs.extension_return (hk : Occurs q u g k) (hq : ∀ n, prob (q n))
    (hu : (u : Filter ℕ) ≤ atTop) (hS : Sides m k) (hg : ∀ a, Sides m (g a))
    {f : I → K → ℂ} (hf : ∀ i, BM (f i)) (hn : tensorValue f k ≠ 0)
    {x : Y → K} (hx : Measurable x) {T : A → I → Y → Y}
    (hT : ∀ a i, MeasurePreserving (T a i) η η)
    (lift : ∀ a, MeasurePreserving (fun y i => x (T a i y)) η (g a : Measure (I → K)))
    (Q : I → (Y → ℂ) → Prop) (hd : ∀ i, SlotApprox η (Q i) (f i ∘ x)) :
    ∃ F : I → Y → ℂ, (∀ i, BM (F i)) ∧ (∀ i, Q i (F i)) ∧
      Joint.Strip.Positive (fun n => Joint.Strip.mean (q n)
        (fun a => ‖∫ y, ∏ i, F i (T a i y) ∂η‖)) := by
  have hb (i) : BM (f i ∘ x) := by
    obtain ⟨h,C,hC,hb⟩ := hf i
    exact ⟨h.comp hx,C,hC,fun y => hb (x y)⟩
  have hδ : 0 < ‖tensorValue f k‖ / 4 := div_pos (norm_pos_iff.mpr hn) (by norm_num)
  obtain ⟨F,hF,hQ,ha⟩ := telescope η Q _ hb hd hδ
  let z (a : A) := ∫ y, ∏ i, F i (T a i y) ∂η
  have herr (a) : ‖z a - tensorValue f (g a)‖ ≤ ‖tensorValue f k‖ / 4 := by
    have eq : tensorValue f (g a) = ∫ y, ∏ i, f i (x (T a i y)) ∂η := by
      unfold tensorValue
      rw [← (lift a).map_eq]
      exact integral_map (lift a).measurable.aemeasurable
        (univ.measurable_prod fun i _ => (hf i).1.comp (measurable_pi_apply i)).aestronglyMeasurable
    have h := ha _ (translated_sides hT a)
    rw [translated_tensor hT a hb,translated_tensor hT a hF] at h
    rw [norm_sub_rev,eq]
    exact h
  obtain ⟨c,hc,he⟩ := hk.tensor_return hq hS hg hf hn
  choose B _ hB using fun i => (hF i).2
  have hbound (a) : ‖z a‖ ≤ ∏ i, B i := by
    have h (y) : ‖∏ i, F i (T a i y)‖ ≤ ∏ i, B i := by
      rw [norm_prod]
      exact prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => hB i _)
    simpa [z] using norm_integral_le_of_norm_le_const (ae_of_all η h)
  exact ⟨F,hF,hQ,positive_mean_norm hq hbound hδ
    ⟨c,hc,(he.frequently.filter_mono hu).mono fun _ h => h z herr⟩⟩

end Dynamics.JointRotation.Join
