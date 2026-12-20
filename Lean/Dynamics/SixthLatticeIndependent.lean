import Dynamics.SixthLatticeReturn

/-! # From a positive return of a projected tensor to the fixed lattice of (7)
The anchor function has no time shift. Use the unit function and
FibreTransport.no_anchor when the retained family has only moving slots.
The source system need only preserve measure. Only two product laws from the manuscript are needed for the coupling. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset Topology
open scoped Classical ComplexConjugate InnerProductSpace
namespace Dynamics.JointRotation.Join
open Dynamics.Joint.Strip
open Dynamics.Joint.Strip.Labels

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000

variable {J Y : Type} [MeasurableSpace Y]

variable {U : Type} [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ]
    {η : Measure Y} [IsProbabilityMeasure η] {κ : Kernel U Y} [IsMarkovKernel κ]

variable {X Ω V Γ : Type} [Countable X] [Fintype J] (D : Setting J U) [SecondCountableTopology D.H]
    [MeasurableSpace Ω] [MeasurableSpace V] [StandardBorelSpace Ω]
    [StandardBorelSpace U] [StandardBorelSpace V]
    {ρ : Measure Ω} [IsProbabilityMeasure ρ] {ν : Measure V}
    [AddCommGroup Γ] [Countable Γ] [MeasurableSpace Γ] [AddAction Γ U]
    [MeasurableVAdd Γ U] [VAddInvariantMeasure Γ U μ]


variable {Z : Type} [MeasurableSpace Z] {β : Measure Z} [SFinite β]

omit [IsProbabilityMeasure μ] [StandardBorelSpace Ω] [StandardBorelSpace U] [IsProbabilityMeasure ρ] in
theorem source_coverage {x : Ω → U} {b : Ω → Z}
    (mx : Measurable x) (mb : Measurable b)
    (pair : ρ.map (fun ω => (x ω,b ω)) = μ.prod β)
    {E : Set Z} (mE : MeasurableSet E) (pE : 0 < β E) :
    μ ≪ (ρ.restrict (b ⁻¹' E)).map x := by
  intro s hs
  let S := toMeasurable ((ρ.restrict (b ⁻¹' E)).map x) s
  have mS : MeasurableSet S := measurableSet_toMeasurable _ _
  have null : (ρ.restrict (b ⁻¹' E)).map x S = 0 := (measure_toMeasurable _).trans hs
  have zero : μ S * β E = 0 := by
    rw [← Measure.prod_prod,← pair,Measure.map_apply (mx.prodMk mb) (mS.prod mE)]
    rw [Measure.map_apply mx mS,Measure.restrict_apply (mx mS)] at null
    exact null
  exact measure_mono_null (subset_toMeasurable _ _) ((mul_eq_zero.mp zero).resolve_right pE.ne')

theorem fixed_of_independent_transport (time : X → J → ℤ) (q : ℕ → X → ℝ) (law : ∀ n, prob (q n))
    (u : Y → U) (hu : Measurable u) (decomp : η = κ ∘ₘ μ)
    (χ f : J → Y → ℂ) (hχ : ∀ j, BM (χ j)) (hf : ∀ j, BM (f j))
    (R : J → ℤ → Y ≃ᵐ Y) (d : FibreTransport D μ κ u χ f R)
    (φ : Y → ℂ) (hφ : BM φ) (anchor : ∀ v, D.I v) (ha : d.Anchor φ anchor)
    (pos : Positive (fun n => mean (q n) (fun t => ‖∫ y, φ y * ∏ j,
      lineProjection κ u (χ j) (f j) (R j (time t j) y) ∂η‖)))
    (sq : ∀ᵐ v ∂μ, ∀ᵐ z ∂(κ v).prod (κ v),
      Tendsto (fun n => square (fun m : ℕ => fun y => f D.i (R D.i m y)) n z) atTop (𝓝 0))
    (B : Γ → D.Q)
    (acts : ∀ g, ∀ᵐ u ∂μ, Carries (D.name u) (D.name (g +ᵥ u)) (B g))
    (T : J → Equiv.Perm U) (pres : ∀ j, JointRotation.Pres μ (T j))
    (ident : ∀ j n, D.T j n = ⇑((T j)^n))
    (generated : ∀ j n, ∃ g : Γ, D.T j n = (g +ᵥ ·))
    (commute : ∀ j t (g : Γ) u, D.T j t (g +ᵥ u) = g +ᵥ D.T j t u)
    (coord : ∀ᵐ u ∂μ, ∃ h : D.H → ℝ, Continuous h ∧ (∀ a, 0 < h (D.name u a)) ∧
      Summable (fun a => (h (D.name u a)) ^ 2))
    (x : Ω → U) (y : Ω → V) (mx : Measurable x) (my : Measurable y)
    (xy : ρ.map (fun ω => (y ω,x ω)) = ν.prod μ)
    (b : Ω → Z) (mb : Measurable b)
    (xb : ρ.map (fun ω => (x ω,b ω)) = μ.prod β)
    {L : V → Type} [∀ v, AddCommGroup (L v)] (w : ∀ v, L v → D.H) (p : Ω → D.Q)
    (mp : ∀ (c : D.H) (q : D.Q), Measurable (fun ω => dist (p ω +ᵥ c) (q +ᵥ c)))
    {E : Set Z} (mE : MeasurableSet E) (pE : 0 < β E)
    (carr : ∀ᵐ ω ∂ρ, b ω ∈ E → Carries (D.name (x ω)) (w (y ω)) (p ω))
    (a : ∀ u, ℕ → D.I u) (sur : ∀ u, Function.Surjective (a u))
    (near : ∀ j c, Measurable (fun u => dist (D.b j u) c))
    (meas : ∀ j n, Measurable (fun u => dist (D.name u (a u n)) (D.b j u)))
    : FixedRelation time q := by
  have ac : ρ.map (fun ω => (y ω,x ω)) ≪ ν.prod μ := by
    rw [xy]
  exact fixed_of_covered_transport D time q law u hu decomp χ f hχ hf R d φ hφ anchor ha pos
    sq B acts T pres ident generated commute coord x y mx my ac w p mp (mb mE)
    (source_coverage mx mb xb mE pE) carr a sur near meas

end Dynamics.JointRotation.Join
