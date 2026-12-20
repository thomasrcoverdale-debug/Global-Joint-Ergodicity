import Dynamics.JoinShift

/-! The limiting compact law is a joining. Its coordinate marginals
are the coded source law, and it is invariant under diagonal shifts. -/

open Filter MeasureTheory Topology Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join

variable {ι X K : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ} {u : Ultrafilter ℕ}
  [TopologicalSpace K] [CompactSpace K] [SecondCountableTopology K] [TopologicalSpace.MetrizableSpace K]
  [MeasurableSpace K] [BorelSpace K] {code : X → K}
  {ν : Measure (Slots ι → K)} [IsProbabilityMeasure ν]

omit [CompactSpace K] [SecondCountableTopology K] in
theorem measure_ext {ν η : Measure K} [IsFiniteMeasure ν] [IsFiniteMeasure η]
    (h : ∀ F : K → ℂ, Continuous F → (∫ y, F y ∂ν) = ∫ y, F y ∂η) : ν = η := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have he := h (fun y => (f y : ℂ)) (Complex.continuous_ofReal.comp f.continuous)
  rw [integral_complex_ofReal,integral_complex_ofReal] at he
  exact Complex.ofReal_injective he

omit [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] [CompactSpace K]
    [SecondCountableTopology K] [TopologicalSpace.MetrizableSpace K] [BorelSpace K] [Fintype ι] in
theorem GraphLimit.tensors (hg : GraphLimit μ U ρ u code ν)
    (s : Finset (Slots ι)) (f : Slots ι → K → ℂ) (hf : ∀ j, Continuous (f j)) :
    (∫ y, ∏ j ∈ s, f j (y j) ∂ν) = moment μ U ρ u s (fun j x => f j (code x)) := by
  have hc : Continuous (fun y : Slots ι → K => ∏ j ∈ s, f j (y j)) :=
    continuous_finset_prod _ (fun j _ => (hf j).comp (continuous_apply j))
  exact (hg _ hc).limUnder_eq.symm

omit [Fintype ι] [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    [TopologicalSpace.MetrizableSpace K] [SecondCountableTopology K] in
theorem GraphLimit.product (hg : GraphLimit μ U ρ u code ν) (hc : Measurable code)
    (hu : (u : Filter ℕ) ≤ atTop) {s : Finset (Slots ι)} (hs : Independent μ U ρ atTop s)
    (f : Slots ι → K → ℂ) (hf : ∀ j, Continuous (f j)) :
    (∫ y, ∏ j ∈ s, f j (y j) ∂ν) = ∏ j ∈ s, ∫ x, f j (code x) ∂μ := by
  have bm (j) : BM (fun x => f j (code x)) := by
    obtain ⟨C,hC⟩ := (isCompact_range (hf j).norm).bddAbove
    exact ⟨(hf j).measurable.comp hc,max C 0,le_max_right _ _,fun x =>
      (hC (Set.mem_range_self (code x))).trans (le_max_left _ _)⟩
  rw [hg.tensors s f hf, moment]
  exact ((hs _ bm).mono_left hu).limUnder_eq

omit [Fintype ι] [SecondCountableTopology K] in
theorem GraphLimit.marginal (hg : GraphLimit μ U ρ u code ν) (hc : Measurable code)
    (hl : ∀ n, Law (ρ n)) (hu : ∀ i, Pres μ (U i))
    (hfree : (u : Filter ℕ) ≤ atTop) (j : Slots ι) :
    ν.map (fun y => y j) = μ.map code := by
  apply measure_ext
  intro F hF
  rw [integral_map (measurable_pi_apply j).aemeasurable hF.aestronglyMeasurable,
    integral_map hc.aemeasurable hF.aestronglyMeasurable]
  simpa only [prod_singleton] using
    hg.product hc hfree (singleton_independent hl hu j) (fun _ => F) (fun _ => hF)

omit [IsProbabilityMeasure μ] [CompactSpace K] in
theorem GraphLimit.invariant (hg : GraphLimit μ U ρ u code ν)
    (hu : ∀ i, Pres μ (U i)) (co : ∀ i j, Commute (U i) (U j))
    (i : ι) (m : ℤ) (T : K → K) (ht : Continuous T)
    (eq : ∀ x, code ((U i ^ m) x) = T (code x)) :
    MeasurePreserving (fun y : Slots ι → K => fun j => T (y j)) ν ν := by
  let D (y : Slots ι → K) := fun j => T (y j)
  have hD : Continuous D := continuous_pi fun j => ht.comp (continuous_apply j)
  refine ⟨hD.measurable,?_⟩
  apply measure_ext
  intro F hF
  rw [integral_map hD.measurable.aemeasurable hF.aestronglyMeasurable]
  refine tendsto_nhds_unique (hg (F ∘ D) (hF.comp hD)) ((hg F hF).congr fun n => ?_)
  apply congrArg (expect (twice (ρ n)))
  funext p
  rw [← pres_integral_complex μ (hu i) m]
  refine integral_congr_ae (ae_of_all μ fun x => ?_)
  apply congrArg F
  funext j
  have commute : Commute (U i) (useMap U j) := by cases j <;> exact co i _
  change code ((useMap U j ^ slot p j) ((U i ^ m) x)) = T (code ((useMap U j ^ slot p j) x))
  rw [← eq,← Equiv.Perm.mul_apply,(commute.symm.zpow_zpow _ _).eq,Equiv.Perm.mul_apply]

end Dynamics.JointRotation.Join
