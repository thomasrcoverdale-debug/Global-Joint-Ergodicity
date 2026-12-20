import Dynamics.FifthSquareEdges
import Dynamics.FourthLines

/-! # Comparing an edge with the actual regression projection
The index and the opposite block together record the complement of
the marked cell. Their joint distribution need not be a product.
We test the adjoint on each index fibre, then separate the fibres by
indicator functions and use separability only in the opposite block. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set ContinuousLinearMap
open scoped Classical InnerProduct InnerProductSpace ComplexConjugate
namespace Dynamics.JointRotation.Plane.Shared.Edge
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 1536

theorem measurable_fibre_version {Ω A : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace A] [StandardBorelSpace A] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : Ω → A} (hp : Measurable p) (w : Lp ℂ 2 μ)
    {H : Ω → ℂ} (hw : ⇑w =ᵐ[μ] H) (hc : ∀ x y, p x = p y → H x = H y) :
    ∃ G : A → ℂ, Measurable G ∧ ⇑w =ᵐ[μ] G ∘ p := by
  letI : Nonempty Ω := ⟨hw.exists.choose⟩
  let k := Join.cells μ p
  let G (a) := ∫ y, w y ∂k a
  have mg : Measurable G := ((Lp.stronglyMeasurable w).integral_kernel (κ := k)).measurable
  have hw' : ∀ᵐ y ∂k ∘ₘ μ.map p, w y = H y := by
    rw [← Join.cells.mixture hp]
    exact hw
  have eq : ∀ᵐ a ∂μ.map p, ∀ x, p x = a → G a = H x := by
    filter_upwards [Measure.ae_ae_of_ae_comp hw',Join.cells.read (η := μ) hp] with a ha ea
    intro x ex
    have e : (fun y => w y) =ᵐ[k a] fun _ => H x := by
      filter_upwards [ha,ea] with y hy ey
      exact hy.trans (hc y x (ey.trans ex.symm))
    exact (integral_congr_ae e).trans (by simp)
  refine ⟨G,mg,hw.trans ?_⟩
  filter_upwards [ae_of_ae_map hp.aemeasurable eq] with x hx
  exact (hx x rfl).symm

variable {Ω I X Y : Type} [MeasurableSpace Ω] [MeasurableSpace I] [MeasurableSpace X]
  [MeasurableSpace Y] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {α : Measure X} {β : Measure Y} [IsProbabilityMeasure α]
  {x : Ω → X} {y : Ω → Y} {i : Ω → I} (F : Edge I α β)
  (hx : MeasurePreserving x μ α) (hi : Measurable i) (hy : Measurable y)
  (law : μ.map (fun z => (i z,x z,y z)) = μ.map i ⊗ₘ F.law)

include hx hi hy law in
theorem edge_integral (g : I × X × Y → ℂ) (mg : Measurable g)
    (ig : Integrable (fun z => g (i z,x z,y z)) μ) :
    (∫ z, g (i z,x z,y z) ∂μ) = ∫ t, ∫ z, g (t,z) ∂F.law t ∂μ.map i := by
  haveI := isProbabilityMeasure_map (μ := μ) hi.aemeasurable
  haveI := F.markov
  have m := hi.prodMk (hx.measurable.prodMk hy)
  have ig' := (integrable_map_measure mg.aestronglyMeasurable m.aemeasurable).mpr ig
  rw [← integral_map m.aemeasurable mg.aestronglyMeasurable,law]
  rw [law] at ig'
  exact Measure.integral_compProd ig'

include hx hi hy law in
theorem regression_inner (u : Lp ℂ 2 α) (w : Lp ℂ 2 μ)
    (G : I × Y → ℂ) (mg : Measurable G) (eg : ⇑w =ᵐ[μ] fun z => G (i z,y z)) :
    ⟪((pull hx)†) w,u⟫_ℂ =
      ∫ t, ∫ z, ⟪G (t,z.2),u z.1⟫_ℂ ∂F.law t ∂μ.map i := by
  let g := fun z : I × X × Y => ⟪G (z.1,z.2.2),u z.2.1⟫_ℂ
  have m : Measurable g := (mg.comp (measurable_fst.prodMk measurable_snd.snd)).inner
    ((Lp.stronglyMeasurable u).measurable.comp measurable_snd.fst)
  have e : (fun z => ⟪w z,pull hx u z⟫_ℂ) =ᵐ[μ] fun z => g (i z,x z,y z) := by
    filter_upwards [eg,Lp.coeFn_compMeasurePreserving u hx] with z hz ez
    exact congrArg₂ (fun a b : ℂ => ⟪a,b⟫_ℂ) hz ez
  rw [adjoint_inner_left,L2.inner_def]
  exact (integral_congr_ae e).trans (F.edge_integral hx hi hy law g m
    ((L2.integrable_inner w (pull hx u)).congr e))

include hx hi hy law in
theorem sections_L2 (w : Lp ℂ 2 μ) (G : I × Y → ℂ) (mg : Measurable G)
    (eg : ⇑w =ᵐ[μ] fun z => G (i z,y z)) :
    ∀ᵐ t ∂μ.map i, MemLp (fun y => G (t,y)) 2 β := by
  haveI := isProbabilityMeasure_map (μ := μ) hi.aemeasurable
  haveI := F.markov
  let g := fun z : I × X × Y => G (z.1,z.2.2)
  have m : Measurable g := mg.comp (measurable_fst.prodMk measurable_snd.snd)
  have h := hi.prodMk (hx.measurable.prodMk hy)
  have l : MemLp g 2 (μ.map (fun z => (i z,x z,y z))) :=
    (memLp_map_measure_iff m.aestronglyMeasurable h.aemeasurable).mpr
      ((memLp_congr_ae eg).mp (Lp.memLp w))
  rw [law] at l
  have l' := (memLp_two_iff_integrable_sq_norm l.1).mp l
  filter_upwards [((Measure.integrable_compProd_iff l'.1).mp l').1] with t ht
  have md : Measurable (fun y => G (t,y)) := mg.comp measurable_prodMk_left
  apply (memLp_two_iff_integrable_sq_norm md.aestronglyMeasurable).mpr
  exact ((F.right t).integrable_comp (md.norm.pow_const 2).aestronglyMeasurable).mp ht

omit [IsProbabilityMeasure α] in
theorem op_pairing (t : I) (u : Lp ℂ 2 α) (v : Lp ℂ 2 β) :
    ⟪F.op t v,u⟫_ℂ = ∫ z, ⟪v z.2,u z.1⟫_ℂ ∂F.law t := by
  rw [op,coupling_inner]
  change (∫ z, ⟪v z.2,u z.1⟫_ℂ ∂(F.law t).map id) = _
  rw [Measure.map_id]

include hx hi hy law in
theorem null_regression (u : Lp ℂ 2 α) (hu : ∀ᵐ t ∂μ.map i, ((F.op t)†) u = 0)
    (w : Lp ℂ 2 μ) (G : I × Y → ℂ) (mg : Measurable G)
    (eg : ⇑w =ᵐ[μ] fun z => G (i z,y z)) :
    ⟪((pull hx)†) w,u⟫_ℂ = 0 := by
  rw [F.regression_inner hx hi hy law u w G mg eg]
  apply integral_eq_zero_of_ae
  filter_upwards [hu,F.sections_L2 hx hi hy law w G mg eg] with t et lt
  let v := lt.toLp (fun y => G (t,y))
  have ev := (F.right t).quasiMeasurePreserving.ae_eq_comp lt.coeFn_toLp
  have eq : (∫ z, ⟪G (t,z.2),u z.1⟫_ℂ ∂F.law t) = ⟪F.op t v,u⟫_ℂ := by
    rw [F.op_pairing]
    apply integral_congr_ae
    filter_upwards [ev] with z ez
    exact congrArg (fun a => ⟪a,u z.1⟫_ℂ) ez.symm
  rw [eq,← adjoint_inner_right,et,inner_zero_right]
  rfl

end Dynamics.JointRotation.Plane.Shared.Edge
