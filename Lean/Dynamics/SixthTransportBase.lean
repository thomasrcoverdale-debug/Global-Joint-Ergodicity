import Dynamics.SixthTransportReadable
import Dynamics.SixthTransportNames
import Dynamics.FifthMatching

/-! # Selecting the earlier base before the countable local family -/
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

theorem positive_fibre {Ω : Type} {H : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    [StandardBorelSpace Ω] {σ : Measure Ω} [IsProbabilityMeasure σ] (hh : H ≤ m)
    {f : Ω → ℂ} (hn : (∫ w, f w ∂σ) ≠ 0) {Good : Ω → Prop} (hg : ∀ᵐ w ∂σ, Good w) :
    ∃ a, Good a ∧ (∫ w, f w ∂condExpKernel σ H a) ≠ 0 := by
  let κ := (condExpKernel σ H).comap id (measurable_id'' hh)
  have dec : σ = κ ∘ₘ σ := by
    symm
    refine Eq.trans ?_ (condExpKernel_comp_trim hh)
    ext s hs
    rw [Measure.bind_apply hs (Kernel.aemeasurable _),Measure.bind_apply hs (Kernel.aemeasurable _),
      lintegral_trim hh (measurable_condExpKernel hs)]
    rfl
  have hi : Integrable f σ := by
    by_contra no
    exact hn (integral_undef no)
  rw [fibre_integral dec hi] at hn
  by_contra! bad
  exact hn (integral_eq_zero_of_ae (hg.mono fun a ha => bad a ha))

namespace Obstruction
variable {o : Obstruction μ U ρ} [CompactSpace (Metric.closedBall (0:ℂ) o.R)]
  (A : Data μ U ρ (encode U o.hb) o.u o.s)
  (B : Obj A.layout)
instance baseFibre.prob (a : (B.val.base.L 1).X) : IsProbabilityMeasure (baseFibre A B a) := by
  unfold baseFibre
  infer_instance

theorem base_bottom :
    ∀ᵐ a ∂(B.val.base.L 1).μ, ∀ᵐ w ∂baseFibre A B a, A.bottom B w = A.bottom B a := by
  let Y := (B.val.base.L 0).X
  let C := generateSetAlgebra (MeasurableSpace.countableGeneratingSet Y)
  have alg : IsSetAlgebra C := isSetAlgebra_generateSetAlgebra
  have gen : MeasurableSpace.generateFrom C = (B.val.base.L 0).m :=
    generateFrom_generateSetAlgebra_eq.trans MeasurableSpace.generateFrom_countableGeneratingSet
  have hc : C.Countable := countable_generateSetAlgebra MeasurableSpace.countable_countableGeneratingSet
  haveI : Countable C := hc.to_subtype
  have measurable (s : C) : MeasurableSet s.val := by
    rw [← gen]
    exact MeasurableSpace.measurableSet_generateFrom s.property
  have piC : IsPiSystem C := fun _ hs _ ht _ => alg.inter_mem hs ht
  have ev (s : C) : ∀ᵐ a ∂(B.val.base.L 1).μ, ∀ᵐ w ∂baseFibre A B a,
      A.bottom B w s.val = A.bottom B a s.val := by
    have mf : Measurable[(A.layout.earlier 0).read B.val,B.val.label 0]
        (B.val.base.face (A.layout.last 0 A.ref)) := Measurable.of_comap_le le_rfl
    have mp : Measurable[(A.layout.earlier 0).read B.val] (fun w => A.bottom B w s.val) :=
      (measurable_condExpKernel (measurable s)).comp mf
    filter_upwards [Axis.keep_code (Field.sub B.val (A.layout.earlier 0)) mp
      (ae_of_all (B.val.base.L 1).μ fun _ => trivial)] with a ha
    exact ha.mono fun _ h => h.1
  filter_upwards [ae_all_iff.mpr ev] with a ha
  filter_upwards [ae_all_iff.mpr ha] with w hw
  exact Measure.ext_of_generateFrom_of_iUnion C (fun _ => Set.univ)
    gen.symm piC (Set.iUnion_const _) (fun _ => alg.univ_mem) (fun _ => measure_ne_top _ _)
    (fun _ hs => hw ⟨_,hs⟩)

theorem Marked.select_base (extn : Nonempty (Map A.raw B.val))
    {f : Slots ι → Model U o.R → ℂ} (h : o.Marked o.index f)
    {Good : (B.val.base.L 1).X → Prop} (hg : ∀ᵐ w ∂(B.val.base.L 1).μ, Good w) :
    ∃ a, (∀ᵐ w ∂baseFibre A B a, Good w ∧ GoodGlobal A B w ∧ A.bottom B w = A.bottom B a) ∧
      (∫ w, tensorValue (fun j : o.s => f j.val) (keep o.s (globalPoint A B w)) ∂baseFibre A B a) ≠ 0 := by
  apply positive_fibre (Field.sub B.val (A.layout.earlier 0)) (global_signal A B h).2
  filter_upwards [base_bottom A B,ae_inside (Field.sub B.val (A.layout.earlier 0))
    (hg.and (good_globals A B extn h))] with a ha hw
  filter_upwards [hw,ha] with w h e
  exact ⟨h.1,h.2,e⟩

end Obstruction
end Dynamics.JointRotation.Join
