import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-!
# Countable presentations of factors

An arbitrary subfield of a countably generated finite measure space can be
coded, up to null sets, by a measurable Cantor-valued map. We use separability
of the set of its indicators in the ambient L¹. In particular the coding works
for factors that are only given as subfields, with no point-set presentation.
-/
open MeasureTheory TopologicalSpace Filter
open scoped Classical
noncomputable section

namespace Dynamics.JointRotation.Join

variable {K : Type} {D : MeasurableSpace K} [M : MeasurableSpace K] {μ : Measure K}
  {d : K → ℕ → Bool}

structure FactorCode (μ : Measure K) (D : MeasurableSpace K) (d : K → ℕ → Bool) : Prop where
  le : D ≤ M
  measurable : Measurable[D] d
  events : ∀ s : Set K, MeasurableSet[D] s →
    ∃ t : Set K, MeasurableSet[MeasurableSpace.comap d inferInstance] t ∧ s =ᵐ[μ] t

theorem FactorCode.condExp [IsFiniteMeasure μ] {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (h : FactorCode μ D d)
    {f : K → E} (hf : Integrable f μ) :
    μ[f|MeasurableSpace.comap d inferInstance] =ᵐ[μ] μ[f|D] := by
  have hd := h.measurable.comap_le
  refine ae_eq_condExp_of_forall_setIntegral_eq (μ := μ) h.le hf
    (fun _ _ _ => integrable_condExp.integrableOn) ?_
    ((stronglyMeasurable_condExp.mono hd).aestronglyMeasurable)
  intro s hs _
  obtain ⟨t,ht,eq⟩ := h.events s hs
  rw [setIntegral_congr_set eq, setIntegral_condExp (hd.trans h.le) hf ht,
    setIntegral_congr_set eq]

theorem exists_factorCode (μ : @Measure K M) [IsFiniteMeasure μ] [@MeasurableSpace.CountablyGenerated K M]
    (hD : D ≤ M) : ∃ d : K → ℕ → Bool, FactorCode μ D d := by
  haveI : Fact ((1 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  let S : Set (Lp ℝ 1 μ) := {f | ∃ s : Set K, MeasurableSet[D] s ∧
    ⇑f =ᵐ[μ] s.indicator (fun _ => (1 : ℝ))}
  have test (s : Set K) (hs : MeasurableSet[D] s) :
      ∃ f : S, ⇑f.val =ᵐ[μ] s.indicator (fun _ => (1 : ℝ)) := by
    have eq := @indicatorConstLp_coeFn K ℝ M 1 μ _ s (hD _ hs) (measure_ne_top μ s) (1:ℝ)
    exact ⟨⟨_,s,hs,eq⟩,eq⟩
  haveI : Nonempty S := (test ∅ (@MeasurableSet.empty K D)).nonempty
  let a := denseSeq S
  choose b hb eq using fun n => show ∃ s : Set K, MeasurableSet[D] s ∧
    ⇑(a n).val =ᵐ[μ] s.indicator (fun _ => (1 : ℝ)) from (a n).property
  let d : K → ℕ → Bool := fun x n => decide (x ∈ b n)
  have hd : Measurable[D] d := by
    letI : MeasurableSpace K := D
    apply measurable_pi_lambda
    intro n
    apply measurable_to_bool
    simpa only [d,Set.preimage,Set.mem_singleton_iff,Bool.decide_iff,Set.setOf_mem_eq] using hb n
  let A := MeasurableSpace.comap d inferInstance
  have ha : A ≤ M := hd.comap_le.trans hD
  have hb' (n) : MeasurableSet[A] (b n) := by
    have f : Measurable[A] d := Measurable.of_comap_le le_rfl
    have ht := ((measurable_pi_apply n).comp f) (measurableSet_singleton true)
    simpa only [Set.preimage, Function.comp_apply,d,Set.mem_singleton_iff,Bool.decide_iff,
      Set.setOf_mem_eq] using ht
  have all (f : S) : AEStronglyMeasurable[A] f.val μ := by
    have closed : IsClosed {g : Lp ℝ 1 μ | AEStronglyMeasurable[A] g μ} :=
      isClosed_aestronglyMeasurable ha
    apply closure_minimal _ (closed.preimage (continuous_subtype_val (p := (· ∈ S))))
      (denseRange_denseSeq S f)
    rintro _ ⟨n,rfl⟩
    exact ((stronglyMeasurable_const.indicator (hb' n)).aestronglyMeasurable).congr (eq n).symm
  refine ⟨d,@FactorCode.mk K M μ D d hD hd ?_⟩
  intro s hs
  obtain ⟨f,hf⟩ := test s hs
  obtain ⟨g,hg,e⟩ := all f
  refine ⟨{x | g x = 1},hg.measurableSet_eq_fun stronglyMeasurable_const,?_⟩
  apply eventuallyEq_set.mpr
  filter_upwards [e.symm.trans hf] with x hx
  by_cases h : x ∈ s <;> simp [hx,h]

variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}

/-- Transfer of events identifies the whole code by a single measurable map.
Only the target coordinate needs the reference marginal. -/
theorem FactorCode.transfer {p q : Ω → K} (h : FactorCode μ D d)
    (hq : MeasurePreserving q ν μ)
    (ht : ∀ S, MeasurableSet[D] S → ∃ T, MeasurableSet[D] T ∧
      ∀ᵐ y ∂ν, p y ∈ S ↔ q y ∈ T) :
    ∃ F : (ℕ → Bool) → ℕ → Bool, Measurable F ∧ ∀ᵐ y ∂ν, d (p y) = F (d (q y)) := by
  have bit (n : ℕ) : ∃ B : Set (ℕ → Bool), MeasurableSet B ∧
      ∀ᵐ y ∂ν, d (p y) n = true ↔ d (q y) ∈ B := by
    have hm : Measurable[D] (fun x => d x n) := (measurable_pi_apply n).comp h.measurable
    obtain ⟨t,ht',e⟩ := ht _ (hm (measurableSet_singleton true))
    obtain ⟨_,⟨b,hb,rfl⟩,eq⟩ := h.events t ht'
    refine ⟨b,hb,?_⟩
    filter_upwards [e,hq.quasiMeasurePreserving.ae eq.mem_iff] with y hy he
    exact hy.trans he
  choose b hb eq using bit
  refine ⟨fun x n => decide (x ∈ b n),?_,?_⟩
  · apply measurable_pi_lambda
    intro n
    apply measurable_to_bool
    simpa only [Set.preimage,Set.mem_singleton_iff,Bool.decide_iff,Set.setOf_mem_eq] using hb n
  · filter_upwards [ae_all_iff.mpr eq] with y hy
    funext n
    simp [← hy n]

/-- A countable tuple of parameters can then be read from the one coordinate. -/
theorem FactorCode.transfer_pi {I : Type} [Countable I] {p : Ω → I → K} {q : Ω → K}
    (h : FactorCode μ D d) (hq : MeasurePreserving q ν μ)
    (ht : ∀ i : I, ∀ S, MeasurableSet[D] S → ∃ T, MeasurableSet[D] T ∧
      ∀ᵐ y ∂ν, p y i ∈ S ↔ q y ∈ T) :
    ∃ F : (ℕ → Bool) → I → ℕ → Bool, Measurable F ∧
      ∀ᵐ y ∂ν, (fun i => d (p y i)) = F (d (q y)) := by
  choose f hf eq using fun i => h.transfer (p := fun y => p y i) hq (ht i)
  refine ⟨fun x i => f i x,measurable_pi_lambda _ hf,?_⟩
  filter_upwards [ae_all_iff.mpr eq] with y hy
  exact funext hy

end Dynamics.JointRotation.Join
