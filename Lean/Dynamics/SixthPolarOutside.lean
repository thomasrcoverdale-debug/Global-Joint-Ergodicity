import Dynamics.SixthPolarLands
import Dynamics.NextStationary

/-! # The law of the outside coordinates
One conditional regression of two opposite pairs given the corner is
sufficient for all four triple product laws and the conditional product
of pairs. In particular no independence of the quadruple is used. -/
open MeasureTheory ProbabilityTheory Filter ContinuousLinearMap
open scoped Classical InnerProduct
noncomputable section
namespace Dynamics.JointRotation.Plane.Cut
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 1200
open Shared Stationary Join

private theorem independent {Ω U V : Type} [MeasurableSpace Ω] [MeasurableSpace U]
    [MeasurableSpace V] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {u : Ω → U} {v : Ω → V} (hu : Measurable u) (hv : Measurable v)
    (h : Stable μ (obs u) (obs v) ⊥) :
    ProductLaw μ u v := by
  haveI := isProbabilityMeasure_map (μ := μ) hu.aemeasurable
  haveI := isProbabilityMeasure_map (μ := μ) hv.aemeasurable
  have G : Given μ (obs v) u (fun _ => ()) (Kernel.const Unit (μ.map u)) := by
    apply (given_iff_event_regression hv.comap_le hu measurable_const).mpr
    intro t ht
    refine EventuallyEq.trans ?_ (h _ ⟨t,ht,rfl⟩).symm
    rw [condExp_bot,integral_indicator (hu ht),setIntegral_const]
    simp [Measure.map_apply hu ht,measureReal_def]
  unfold ProductLaw
  symm
  apply Measure.prod_eq
  intro s t hs ht
  rw [Measure.map_apply (hu.prodMk hv) (hs.prod ht)]
  change μ (u ⁻¹' s ∩ v ⁻¹' t) = _
  rw [Set.inter_comm,G.2 _ ⟨t,ht,rfl⟩ _ hs,Measure.map_apply hv ht]
  simp

variable {R Ω X Y I J : Type} [MeasurableSpace R] [MeasurableSpace Ω]
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace I] [MeasurableSpace J]
  {ρ : Measure Ω} [IsProbabilityMeasure ρ] {z : Ω → R}
  {x : Ω → X} {y : Ω → Y} {i : Ω → I} {j : Ω → J}

structure OutsideLaw (ρ : Measure Ω) (x : Ω → X) (y : Ω → Y)
    (i : Ω → I) (j : Ω → J) (z : Ω → R) : Prop where
  xy : ProductLaw ρ x y
  ij : ProductLaw ρ i j
  zx : ProductLaw ρ z x
  zy : ProductLaw ρ z y
  zi : ProductLaw ρ z i
  zj : ProductLaw ρ z j
  first : Stable ρ (obs (fun w => (x w,y w))) (obs (fun w => (z w,i w,j w))) (obs z)

theorem OutsideLaw.switch (h : OutsideLaw ρ x y i j z)
    (hx : Measurable x) (hy : Measurable y) (hi : Measurable i) (hj : Measurable j)
    (hz : Measurable z) : OutsideLaw ρ i j x y z := by
  refine ⟨h.ij,h.xy,h.zi,h.zj,h.zx,h.zy,?_⟩
  have e := h.first
  rw [obs_pair z] at e ⊢
  have r := e.reverse (sup_le hz.comap_le (hi.prodMk hj).comap_le)
    (hx.prodMk hy).comap_le le_sup_left le_rfl
  exact fun _ ha => r _ ((le_sup_right (a := obs z) (b := obs (fun w => (i w,j w)))) _ ha)

theorem OutsideLaw.triples (h : OutsideLaw ρ x y i j z)
    (hx : Measurable x) (hy : Measurable y) (hi : Measurable i) (hj : Measurable j)
    (hz : Measurable z) : Tri ρ x i j ∧ Tri ρ y i j := by
  haveI := isProbabilityMeasure_map (μ := ρ) hx.aemeasurable
  haveI := isProbabilityMeasure_map (μ := ρ) hy.aemeasurable
  haveI := isProbabilityMeasure_map (μ := ρ) hi.aemeasurable
  haveI := isProbabilityMeasure_map (μ := ρ) hj.aemeasurable
  have e := h.first
  rw [obs_pair x,obs_pair z] at e
  have e1 : Stable ρ (obs x) (obs z ⊔ obs (fun w => (i w,j w))) (obs z) :=
    fun _ ha => e _ ((le_sup_left (a := obs x) (b := obs y)) _ ha)
  have e2 : Stable ρ (obs y) (obs z ⊔ obs (fun w => (i w,j w))) (obs z) :=
    fun _ ha => e _ ((le_sup_right (a := obs x) (b := obs y)) _ ha)
  have hm : Measurable[obs z ⊔ obs (fun w => (i w,j w))] (fun w => (i w,j w)) :=
    Measurable.of_comap_le le_sup_right
  have mz : Measurable[obs z ⊔ obs (fun w => (i w,j w))] z :=
    Measurable.of_comap_le le_sup_left
  have ho := sup_le hz.comap_le (hi.prodMk hj).comap_le
  exact ⟨e1.triple hx hm mz ho h.zx h.ij,e2.triple hy hm mz ho h.zy h.ij⟩

variable [StandardBorelSpace Ω] [StandardBorelSpace X] [StandardBorelSpace Y]
  [StandardBorelSpace I] [StandardBorelSpace J] [Nonempty Ω]

theorem OutsideLaw.fibres (h : OutsideLaw ρ x y i j z)
    (hx : Measurable x) (hy : Measurable y) (hi : Measurable i) (hj : Measurable j)
    (hz : Measurable z) : ∀ᵐ r ∂ρ.map z, Fibre ρ (cells ρ z r) x y i j := by
  apply (cells.graph hz).fibres hz hx hy hi hj h.zx h.zy h.zi h.zj
  haveI : Nonempty (X × Y) := Nonempty.map (fun w => (x w,y w)) inferInstance
  let e := fun _ : I × J => ()
  have eq : obs (e ∘ (fun w => (i w,j w))) = ⊥ := MeasurableSpace.comap_const ()
  have first := h.first
  rw [obs_pair z] at first
  have g := Stable.on_cells hz (hx.prodMk hy) (hi.prodMk hj)
    (e := e) measurable_const (by rw [eq,sup_bot_eq]; exact first)
  rw [eq] at g
  exact g.mono fun _ h' => independent (hx.prodMk hy) (hi.prodMk hj) h'

end Dynamics.JointRotation.Plane.Cut
