import Dynamics.AdvanceExtensionTagged

/-! The initial graph-labelled probability spaces and the full first
conditional-product identity. Observations need only be Borel. -/
open MeasureTheory Filter Topology TopologicalSpace ProbabilityTheory
open scoped Classical
noncomputable section

namespace Dynamics.JointRotation.Join.Ordered

section Family
variable {I A : Type} [Fintype I] [TopologicalSpace A] [MetrizableSpace A]
  [MeasurableSpace A] [BorelSpace A] [CompactSpace A]
  [MeasurableSpace (ProbabilityMeasure A)] [BorelSpace (ProbabilityMeasure A)]

def draw : Kernel (ProbabilityMeasure A) A := ⟨_,weak_measurable⟩

instance : IsMarkovKernel (draw (A := A)) :=
  ⟨fun θ => show IsProbabilityMeasure (θ : Measure A) from inferInstance⟩

/-- Draw one independent sample from the same label at each index. -/
def replicate (I : Type) [Fintype I] : Kernel (ProbabilityMeasure A) (I → A) where
  toFun θ := Measure.pi (fun _ : I => (θ : Measure A))
  measurable' := by
    apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
      generateFrom_pi.symm isPiSystem_pi _
    rintro _ ⟨s,hs,rfl⟩
    rw [Set.mem_univ_pi] at hs
    simp only [Measure.pi_pi]
    exact Finset.univ.measurable_prod fun i _ => (Measure.measurable_coe (hs i)).comp weak_measurable

instance : IsMarkovKernel (replicate (A := A) I) :=
  ⟨fun θ => show IsProbabilityMeasure (Measure.pi (fun _ : I => (θ : Measure A))) from
      inferInstance⟩

theorem replicate_test (θ : ProbabilityMeasure A) (F : I → A → ℂ) :
    (∫ z, ∏ i, F i (z i) ∂replicate I θ) = ∏ i, ∫ y, F i y ∂(θ : Measure A) := by
  letI : MeasureSpace A := ⟨(θ : Measure A)⟩
  haveI : SigmaFinite (volume : Measure A) :=
    show SigmaFinite (θ : Measure A) from inferInstance
  exact integral_fintype_prod_eq_prod I F

end Family

variable {ι X K : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X}
  [IsProbabilityMeasure μ] {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ}
  [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K] [CompactSpace K]
  [MetrizableSpace K] [SecondCountableTopology K] {code : X → K}
  {u : Ultrafilter ℕ} {s : Finset (Slots ι)} {d : ℕ}

attribute [local instance high] labelMeas labelBorel labelCompact labelMetric

abbrev State (ι K : Type) [MeasurableSpace K] (d : ℕ) := Label ι K d × Cube ι K d

/-- Sample the global label, then the actual state from that graph law. -/
def initial (σ : Measure (Label ι K d)) : Measure (State ι K d) := σ ⊗ₘ draw

instance (σ : Measure (Label ι K d)) [IsProbabilityMeasure σ] :
    IsProbabilityMeasure (initial σ) := by unfold initial; infer_instance

def planes (t : Finset (Slots ι)) (j₀ : Slots ι) (z : State ι K (d+1)) :
    Label ι K d × (t → Cube ι K d) :=
  (drop j₀ z.1,fun j => read j.1 z.2)

omit [MetrizableSpace K] [CompactSpace K] in
theorem planes_cont (t : Finset (Slots ι)) (j₀ : Slots ι) :
    Continuous (planes (K := K) (d := d) t j₀) :=
  ((drop_cont j₀).comp continuous_fst).prodMk
    (continuous_pi fun j => (read_cont j.val).comp continuous_snd)

variable {hu : ∀ i, Pres μ (U i)} {hc : Measurable code}
    {σ : Measure (Label ι K (d+1))} {τ : Measure (Label ι K d)}

/-- Equation (8), equivalently the first line of (9), as equality of
probability measures on the entire joint Borel sigma algebra. -/
theorem Dist.proper_law (hσ : Dist hu hc ρ u σ) (hτ : Dist hu hc ρ u τ)
    (hs : Minimal μ U ρ u s) {t : Finset (Slots ι)} (ht : t ⊂ s) (j₀ : Slots ι) :
    MeasurePreserving (planes t j₀) (initial σ) (τ ⊗ₘ replicate t) := by
  haveI := hσ.1
  haveI := hτ.1
  have hp := planes_cont (K := K) (d := d) t j₀
  refine ⟨hp.measurable,tagged_ext fun φ hφ F hF => ?_⟩
  let f (z : Label ι K d × (t → Cube ι K d)) := φ z.1 * ∏ i, F i (z.2 i)
  have hf : Continuous f := (hφ.comp continuous_fst).mul
    (continuous_finset_prod _ fun i _ => (hF i).comp ((continuous_apply i).comp continuous_snd))
  have hi : Integrable f (τ ⊗ₘ replicate t) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hg : Integrable (f ∘ planes t j₀) (σ ⊗ₘ draw) :=
    (hf.comp hp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  erw [integral_map hp.measurable.aemeasurable hf.aestronglyMeasurable,
    Measure.integral_compProd hg,Measure.integral_compProd hi]
  simp only [Function.comp_apply,f,planes,integral_const_mul,replicate_test]
  let G (j : Slots ι) := if h : j ∈ t then F ⟨j,h⟩ else fun _ => (0 : ℂ)
  have hG (j) : Continuous (G j) := by
    unfold G
    split
    · exact hF _
    · exact continuous_const
  have hh := hσ.proper hτ hs ht j₀ φ hφ G hG
  simp only [← Finset.prod_coe_sort t,G,dif_pos (Subtype.property _)] at hh
  exact hh

end Dynamics.JointRotation.Join.Ordered
