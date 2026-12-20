import Dynamics.SixthPolarOutside

/-! # Intertwining for all four edges at the same grouped square -/
open MeasureTheory ProbabilityTheory Filter ContinuousLinearMap
open scoped Classical InnerProduct
noncomputable section
namespace Dynamics.JointRotation.Plane.Cut
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 1200
variable {U V W L : Type}
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
variable {Ω X Y I J : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace I] [MeasurableSpace J] [StandardBorelSpace Ω] [StandardBorelSpace X]
  [StandardBorelSpace Y] [StandardBorelSpace I] [StandardBorelSpace J]
  {ρ : Measure Ω} [IsProbabilityMeasure ρ]
  {x : Ω → X} {y : Ω → Y} {i : Ω → I} {j : Ω → J}
  {F : X → V →L[ℂ] U} {G : Y → L →L[ℂ] W}
  {K : I → W →L[ℂ] U} {N : J → L →L[ℂ] V}
variable {R : Type} [MeasurableSpace R] {z : Ω → R}
  [SecondCountableTopology U] [SecondCountableTopology V]
  [SecondCountableTopology W] [SecondCountableTopology L]

theorem OutsideLaw.cross (law : OutsideLaw ρ x y i j z)
    (hx : Measurable x) (hy : Measurable y) (hi : Measurable i) (hj : Measurable j)
    (hz : Measurable z) (rect : ∀ᵐ w ∂ρ, Rect (F (x w)) (G (y w)) (K (i w)) (N (j w))) :
    (∀ᵐ a ∂ρ.map x, active (ρ.map i) K ∘L F a = F a ∘L active (ρ.map j) N) ∧
    (∀ᵐ a ∂ρ.map y, active (ρ.map i) (fun t => (K t)†) ∘L G a =
      G a ∘L active (ρ.map j) (fun t => (N t)†)) ∧
    (∀ᵐ a ∂ρ.map i, active (ρ.map x) F ∘L K a = K a ∘L active (ρ.map y) G) ∧
    (∀ᵐ a ∂ρ.map j, active (ρ.map x) (fun t => (F t)†) ∘L N a =
      N a ∘L active (ρ.map y) (fun t => (G t)†)) := by
  haveI := isProbabilityMeasure_map (μ := ρ) hx.aemeasurable
  haveI := isProbabilityMeasure_map (μ := ρ) hy.aemeasurable
  haveI := isProbabilityMeasure_map (μ := ρ) hi.aemeasurable
  haveI := isProbabilityMeasure_map (μ := ρ) hj.aemeasurable
  obtain ⟨xi,yi⟩ := law.triples hx hy hi hj hz
  obtain ⟨ix,jx⟩ := (law.switch hx hy hi hj hz).triples hi hj hx hy hz
  refine ⟨intertwining hx hi hj xi rect (spans_active _ K) (spans_active _ N),?_,?_,?_⟩
  · exact intertwining (F := G) (G := F) hy hi hj yi (rect.mono fun _ h => h.swap)
      (spans_active _ fun t => (K t)†) (spans_active _ fun t => (N t)†)
  · exact intertwining (F := K) (G := N) hi hx hy ix (rect.mono fun _ h => h.transpose)
      (spans_active _ F) (spans_active _ G)
  · exact intertwining (F := N) (G := K) hj hx hy jx (rect.mono fun _ h => h.flip.transpose)
      (spans_active _ fun t => (F t)†) (spans_active _ fun t => (G t)†)

end Dynamics.JointRotation.Plane.Cut
