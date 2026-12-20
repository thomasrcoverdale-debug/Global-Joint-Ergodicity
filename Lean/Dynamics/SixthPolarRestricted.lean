import Dynamics.SixthPolarLands

/-! # All four restricted edges at the same sample
The triple laws use only the individual triples. No product assumption
on all four arguments is required. -/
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
variable (A : Submodule ℂ U) (B : Submodule ℂ V) (C : Submodule ℂ W) (D : Submodule ℂ L)
  [CompleteSpace A] [CompleteSpace B] [CompleteSpace C] [CompleteSpace D]
  [SecondCountableTopology U] [SecondCountableTopology V]
  [SecondCountableTopology W] [SecondCountableTopology L]



set_option maxHeartbeats 3000000 in
theorem restricted
    (hx : Measurable x) (hy : Measurable y) (hi : Measurable i) (hj : Measurable j)
    (xi : Tri ρ x i j) (yi : Tri ρ y i j) (ix : Tri ρ i x y) (jx : Tri ρ j x y)
    (rect : ∀ᵐ w ∂ρ, Rect (F (x w)) (G (y w)) (K (i w)) (N (j w)))
    (hA : ∀ u, u ∈ A ↔ active (ρ.map x) F u = u ∧ active (ρ.map i) K u = u)
    (hB : ∀ v, v ∈ B ↔ active (ρ.map x) (fun t => (F t)†) v = v ∧ active (ρ.map j) N v = v)
    (hC : ∀ w, w ∈ C ↔ active (ρ.map y) G w = w ∧ active (ρ.map i) (fun t => (K t)†) w = w)
    (hD : ∀ l, l ∈ D ↔ active (ρ.map y) (fun t => (G t)†) l = l ∧
      active (ρ.map j) (fun t => (N t)†) l = l) :
    ∃ (B₁ : B →L[ℂ] B) (D₁ : D →L[ℂ] D) (C₁ : C →L[ℂ] C) (D₂ : D →L[ℂ] D),
    ∀ᵐ ω ∂ρ,
      let f := cut A B (F (x ω))
      let g := cut C D (G (y ω))
      let k := cut A C (K (i ω))
      let n := cut B D (N (j ω))
      Rect f g k n ∧ DenseRange f ∧ DenseRange g ∧ DenseRange k ∧ DenseRange n ∧
      Function.Injective f ∧ Function.Injective k ∧ Function.Injective n ∧
      f† ∘L f = B₁ ∧ g† ∘L g = D₁ ∧ k† ∘L k = C₁ ∧ n† ∘L n = D₂ := by
  haveI := isProbabilityMeasure_map (μ := ρ) hx.aemeasurable
  haveI := isProbabilityMeasure_map (μ := ρ) hy.aemeasurable
  haveI := isProbabilityMeasure_map (μ := ρ) hi.aemeasurable
  haveI := isProbabilityMeasure_map (μ := ρ) hj.aemeasurable
  have xj : Tri ρ x j i := swap_law hx hi hj xi
  have yj : Tri ρ y j i := swap_law hy hi hj yi
  have iy : Tri ρ i y x := swap_law hi hx hy ix
  have jy : Tri ρ j y x := swap_law hj hx hy jx
  obtain ⟨MK,hK⟩ := lands (A := A) (C := C)
    (F := F) (G := G) (K := K) (N := N)
    hx hy hi hj xi ix rect
    hA (fun v hv => ((hC v).mp hv).1)
  obtain ⟨MN,hN⟩ := lands (A := B) (C := D)
    (F := fun b => (F b)†) (G := fun b => (G b)†) (K := N) (N := K)
    hx hy hj hi xj jx (rect.mono fun _ h => h.flip)
    hB (fun v hv => ((hD v).mp hv).1)
  obtain ⟨MK',hK'⟩ := lands (A := C) (C := A)
    (F := G) (G := F) (K := fun b => (K b)†) (N := fun b => (N b)†)
    hy hx hi hj yi iy (rect.mono fun _ h => h.swap)
    hC (fun v hv => ((hA v).mp hv).1)
  obtain ⟨MN',hN'⟩ := lands (A := D) (C := B)
    (F := fun b => (G b)†) (G := fun b => (F b)†) (K := fun b => (N b)†) (N := fun b => (K b)†)
    hy hx hj hi yj jy (rect.mono fun _ h => h.swap.flip)
    hD (fun v hv => ((hB v).mp hv).1)
  obtain ⟨MF,hF⟩ := lands (A := A) (C := B)
    (F := K) (G := N) (K := F) (N := G)
    hi hj hx hy ix xi (rect.mono fun _ h => h.transpose)
    (fun v => (hA v).trans and_comm) (fun v hv => ((hB v).mp hv).2)
  obtain ⟨MG,hG⟩ := lands (A := C) (C := D)
    (F := fun b => (K b)†) (G := fun b => (N b)†) (K := G) (N := F)
    hi hj hy hx iy yi (rect.mono fun _ h => h.swap.transpose)
    (fun v => (hC v).trans and_comm) (fun v hv => ((hD v).mp hv).2)
  obtain ⟨MF',hF'⟩ := lands (A := B) (C := A)
    (F := N) (G := K) (K := fun b => (F b)†) (N := fun b => (G b)†)
    hj hi hx hy jx xj (rect.mono fun _ h => h.flip.transpose)
    (fun v => (hB v).trans and_comm) (fun v hv => ((hA v).mp hv).2)
  obtain ⟨MG',hG'⟩ := lands (A := D) (C := C)
    (F := fun b => (N b)†) (G := fun b => (K b)†) (K := fun b => (G b)†) (N := fun b => (F b)†)
    hj hi hy hx jy yj (rect.mono fun _ h => h.swap.flip.transpose)
    (fun v => (hD v).trans and_comm) (fun v hv => ((hC v).mp hv).2)
  refine ⟨cut B B MF',cut D D MG',cut C C MK',cut D D MN',?_⟩
  filter_upwards [rect,hF,hF',hG,hG',hK,hK',hN,hN'] with w r f f' g g' k k' n n'
  obtain ⟨fd,fi,fg⟩ := f.result f'
  obtain ⟨gd,_,gg⟩ := g.result g'
  obtain ⟨kd,ki,kg⟩ := k.result k'
  obtain ⟨nd,ni,ng⟩ := n.result n'
  exact ⟨cut_rect A B C D r g.maps k.maps n.maps g'.maps,fd,gd,kd,nd,fi,ki,ni,fg,gg,kg,ng⟩

end Dynamics.JointRotation.Plane.Cut
