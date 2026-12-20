import Dynamics.SixthTransport

/-! # The global label determines the conditional original array law -/
open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join
open Plane.Shared Saturation Saturation.Inverse Saturation.Inverse.Ordered Ordered Ordered.Regression
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1536
attribute [local instance high] Ordered.labelMeas Ordered.labelBorel Ordered.labelCompact Ordered.labelMetric
variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X}
  [IsProbabilityMeasure μ] {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ}
namespace Ordered

theorem conditioned_draw {P Y : Type} [MeasurableSpace P] [StandardBorelSpace P]
    [m : MeasurableSpace Y] [StandardBorelSpace Y]
    (σ : Measure P) [IsProbabilityMeasure σ] (κ : Kernel P Y) [IsMarkovKernel κ] :
    ∀ᵐ z ∂σ ⊗ₘ κ, MeasurePreserving Prod.snd
      (condExpKernel (σ ⊗ₘ κ) (globals P Y) z) (κ z.1) := by
  have test (s : Set Y) (hs : MeasurableSet s) :
      ∀ᵐ z ∂σ ⊗ₘ κ, (condExpKernel (σ ⊗ₘ κ) (globals P Y) z).map Prod.snd s = κ z.1 s := by
    let f := ((Prod.snd : P × Y → Y) ⁻¹' s).indicator (fun _ => (1:ℝ))
    have k := regression (ν := σ) (κ := κ) (F := f)
      (stronglyMeasurable_const.indicator (measurable_snd hs))
      ((integrable_const _).indicator (measurable_snd hs))
    filter_upwards [k,condExpKernel_ae_eq_condExp (μ := σ ⊗ₘ κ) globals_le
      (measurable_snd hs)] with z hz he
    rw [Measure.map_apply measurable_snd hs]
    apply (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).mp
    refine (he.trans hz).trans ?_
    change (∫ y, s.indicator (fun _ => (1:ℝ)) y ∂κ z.1) = _
    rw [integral_indicator hs,setIntegral_const,smul_eq_mul,mul_one]
  let C := generateSetAlgebra (MeasurableSpace.countableGeneratingSet Y)
  have alg : IsSetAlgebra C := isSetAlgebra_generateSetAlgebra
  have gen : MeasurableSpace.generateFrom C = m :=
    generateFrom_generateSetAlgebra_eq.trans MeasurableSpace.generateFrom_countableGeneratingSet
  have hc : C.Countable := countable_generateSetAlgebra MeasurableSpace.countable_countableGeneratingSet
  haveI : Countable C := hc.to_subtype
  have measurable (s : C) : MeasurableSet s.val := by
    rw [← gen]
    exact MeasurableSpace.measurableSet_generateFrom s.property
  have piC : IsPiSystem C := fun _ hs _ ht _ => alg.inter_mem hs ht
  filter_upwards [ae_all_iff.mpr (fun s : C => test _ (measurable s))] with z hz
  exact ⟨measurable_snd,Measure.ext_of_generateFrom_of_iUnion C (fun _ => Set.univ)
    gen.symm piC (Set.iUnion_const _) (fun _ => alg.univ_mem) (fun _ => measure_ne_top _ _)
    (fun _ hs => hz ⟨_,hs⟩)⟩

end Ordered
namespace Saturation.Inverse.Ordered
variable {I : Type} {S : Scheme} {D : Layout S I} (B : Obj D) {i j : ℕ}

theorem level_face (f : S.edge i j) :
    ∀ᵐ w ∂(B.val.base.L i).μ, MeasurePreserving (B.val.base.face f)
      (condExpKernel (B.val.base.L i).μ (B.val.label i) w)
      (condExpKernel (B.val.base.L j).μ (B.val.label j) (B.val.base.face f w)) := by
  have hp := B.val.base.preserve f
  apply Relative.kernel_of_regression (B.val.sub _) (B.val.sub _) hp
  intro g hg hb
  have le := (MeasurableSpace.comap_mono (B.val.sub j)).trans hp.measurable.comap_le
  have h := one_test (B.property.face f) (fun _ => le) () (g ∘ B.val.base.face f)
    (hg.comp_measurable (Measurable.of_comap_le le_rfl)) (hb.imp fun _ h _ => h _)
  obtain ⟨b,hb⟩ := hb
  exact h.trans (transfer_ce (B := B.val.base.L j) hp (B.val.sub _)
    ((integrable_const b).mono' hg.aestronglyMeasurable (ae_of_all _ hb)))

theorem level_agrees (f g : S.edge i j) (h : D.sameLabel f g) (w : (B.val.base.L i).X) :
    condExpKernel (B.val.base.L j).μ (B.val.label j) (B.val.base.face f w) =
    condExpKernel (B.val.base.L j).μ (B.val.label j) (B.val.base.face g w) := by
  ext t ht
  let l := fun y => condExpKernel (B.val.base.L j).μ (B.val.label j) y t
  have ml : Measurable[B.val.label j] l := measurable_condExpKernel ht
  have e := B.property.synchronize f g h _ (ml (measurableSet_singleton (l (B.val.base.face g w))))
  show l (B.val.base.face f w) = l (B.val.base.face g w)
  change w ∈ B.val.base.face f ⁻¹' (l ⁻¹' {l (B.val.base.face g w)})
  rw [show B.val.base.face f ⁻¹' (l ⁻¹' {l (B.val.base.face g w)}) =
    B.val.base.face g ⁻¹' (l ⁻¹' {l (B.val.base.face g w)}) from e]
  rfl

end Saturation.Inverse.Ordered
end Dynamics.JointRotation.Join
