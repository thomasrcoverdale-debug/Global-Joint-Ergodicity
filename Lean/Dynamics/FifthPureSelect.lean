import Dynamics.AdvanceExtensionInitial
import Dynamics.AdvanceMarkedGraph
import Dynamics.NextProjectionKernel

/-! # Measurable tests at the barycenter of the distribution of laws -/
open Filter MeasureTheory Topology ProbabilityTheory
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join

set_option maxHeartbeats 850000
set_option synthInstance.maxSize 1024

variable {K A : Type} [TopologicalSpace K] [TopologicalSpace.MetrizableSpace K]
  [MeasurableSpace K] [BorelSpace K] [CompactSpace K]
  {q : ℕ → A → ℝ} {u : Ultrafilter ℕ} {b : Measure K} {f : A → ProbabilityMeasure K}

/-- The barycenter identity on continuous tests determines an actual
mixture identity. It also forces the given measure to be finite. -/
theorem NestedLimit.mixture (h : NestedLimit q u f b) :
    letI : MeasurableSpace (ProbabilityMeasure K) := borel _
    letI : BorelSpace (ProbabilityMeasure K) := ⟨rfl⟩
    ∃ σ : Measure (ProbabilityMeasure K), IsProbabilityMeasure σ ∧
      (∀ G : ProbabilityMeasure K → ℂ, Continuous G →
        Tendsto (fun n => expect (q n) (fun p => G (f p))) (u : Filter ℕ)
          (𝓝 (∫ θ, G θ ∂σ))) ∧ b = Ordered.draw ∘ₘ σ ∧ ∀ᵐ θ ∂σ, Occurs q u f θ := by
  letI : MeasurableSpace (ProbabilityMeasure K) := borel _
  letI : BorelSpace (ProbabilityMeasure K) := ⟨rfl⟩
  obtain ⟨σ,hσ,ht,hb,hs⟩ := h
  haveI : IsFiniteMeasure b := by
    constructor
    apply lt_top_iff_ne_top.mpr
    intro e
    have h1 := hb (fun _ => 1) continuous_const
    simp [integral_const,measureReal_def,e] at h1
  refine ⟨σ,hσ,ht,?_,hs⟩
  apply measure_ext
  intro G hG
  have hi : Integrable G (Ordered.draw ∘ₘ σ) := hG.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  exact (hb G hG).symm.trans (fibre_integral (κ := Ordered.draw) (ν := σ) rfl hi).symm

/-- A nonzero bounded measurable observable on the averaged law remains
nonzero on some supported individual law. -/
theorem NestedLimit.select_measurable (h : NestedLimit q u f b)
    {F : K → ℂ} (hF : BM F) (hne : (∫ y, F y ∂b) ≠ 0) :
    ∃ t : ProbabilityMeasure K, Occurs q u f t ∧ (∫ y, F y ∂(t : Measure K)) ≠ 0 := by
  letI : MeasurableSpace (ProbabilityMeasure K) := borel _
  letI : BorelSpace (ProbabilityMeasure K) := ⟨rfl⟩
  obtain ⟨σ,_,_,hb,hs⟩ := h.mixture
  haveI : IsProbabilityMeasure b := hb.symm ▸ inferInstanceAs (IsProbabilityMeasure (Ordered.draw ∘ₘ σ))
  rw [fibre_integral hb hF.int] at hne
  by_contra! he
  exact hne (integral_eq_zero_of_ae (hs.mono fun t ht => he t ht))

end Dynamics.JointRotation.Join
