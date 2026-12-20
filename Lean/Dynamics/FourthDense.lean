import Dynamics.JRotationBM
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Tests independent of the probability measure
Pull back a fixed countable uniformly dense family on Cantor space. This
works on all fibres at once because each target can be extended measurably
and approximated in the L¹ norm of the particular pushed-forward law.
-/
open MeasureTheory MeasurableSpace TopologicalSpace
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join

theorem exists_dense_tests (K : Type) [MeasurableSpace K] [StandardBorelSpace K] :
    ∃ F : ℕ → K → ℂ, (∀ n, BM (F n)) ∧
      ∀ (μ : Measure K) [IsProbabilityMeasure μ] (f : K → ℂ), BM f →
        ∀ ε : ℝ, 0 < ε → ∃ n, (∫ x, ‖f x - F n x‖ ∂μ) < ε := by
  let e := mapNatBool K
  have he : MeasurableEmbedding e :=
    (measurable_mapNatBool _).measurableEmbedding (injective_mapNatBool _)
  let d := denseSeq C(ℕ → Bool,ℂ)
  have bm (g : C(ℕ → Bool,ℂ)) : BM (g ∘ e) :=
    ⟨g.continuous.measurable.comp he.measurable,‖g‖,norm_nonneg _,fun _ => g.norm_coe_le_norm _⟩
  refine ⟨fun n => d n ∘ e,fun n => bm (d n),?_⟩
  intro μ _ f hf ε hε
  obtain ⟨v,hv,rfl⟩ := he.exists_measurable_extend hf.1 (fun _ => inferInstance)
  haveI : IsProbabilityMeasure (μ.map e) := isProbabilityMeasure_map he.measurable.aemeasurable
  have hi : Integrable v (μ.map e) :=
    (integrable_map_measure hv.aestronglyMeasurable he.measurable.aemeasurable).mpr hf.int
  obtain ⟨g,hg,_⟩ := hi.exists_boundedContinuous_integral_sub_le (half_pos hε)
  rw [integral_map he.measurable.aemeasurable
    (hv.sub g.continuous.measurable).norm.aestronglyMeasurable] at hg
  let u : C(ℕ → Bool,ℂ) := ⟨g,g.continuous⟩
  obtain ⟨n,hn⟩ := Metric.denseRange_iff.mp (denseRange_denseSeq C(ℕ → Bool,ℂ)) u
    (ε / 2) (half_pos hε)
  change dist u (d n) < ε / 2 at hn
  rw [dist_eq_norm] at hn
  refine ⟨n,?_⟩
  have int : Integrable (fun x => ‖v (e x) - g (e x)‖) μ := (hf.sub (bm u)).int.norm
  calc
    _ ≤ ∫ x, (‖v (e x) - g (e x)‖ + ‖u - d n‖) ∂μ := by
      refine integral_mono (hf.sub (bm (d n))).int.norm
        (int.add (integrable_const _)) (fun x => ?_)
      exact (norm_sub_le_norm_sub_add_norm_sub _ (g (e x)) _).trans
        (add_le_add le_rfl ((u - d n).norm_coe_le_norm (e x)))
    _ < ε := by
      rw [integral_add int (integrable_const _),integral_const,measureReal_def,measure_univ,
        ENNReal.toReal_one,one_smul]
      exact (add_lt_add_of_le_of_lt hg hn).trans_eq (add_halves ε)

end Dynamics.JointRotation.Join
