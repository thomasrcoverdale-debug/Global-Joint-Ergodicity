import Dynamics.SixthSignalSquare
import Dynamics.SevenSyncRow

/-! # A single Borel code that determines every relevant row parameter

Store all local parameters and the values of the conditional joint law
on a countable generating algebra. Measurability for this code holds
pointwise, before the choice of profiles or eligible labels.
-/
open MeasureTheory ProbabilityTheory Set MeasurableSpace
open scoped Classical ENNReal
noncomputable section
namespace Dynamics.JointRotation.Join
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 1900

theorem Profiles.code_exists {U Q Y I : Type} [MeasurableSpace U] [MeasurableSpace Q]
    [MeasurableSpace Y] [StandardBorelSpace U] [StandardBorelSpace Y] [Fintype I]
    (ξ : Kernel Q (I → Y)) [IsMarkovKernel ξ] (e : I → Q → U) (H : MeasurableSpace Q)
    (me : ∀ i, Measurable[H] (e i)) (mx : Measurable[H] ⇑ξ) :
    ∃ C : Q → ℕ → Bool, Measurable[H] C ∧ (∀ i, Measurable[MeasurableSpace.comap C inferInstance] (e i)) ∧
      Measurable[MeasurableSpace.comap C inferInstance] ⇑ξ := by
  let D := generateSetAlgebra (countableGeneratingSet (I → Y))
  have alg : IsSetAlgebra D := isSetAlgebra_generateSetAlgebra
  have gen : generateFrom D = (inferInstance : MeasurableSpace (I → Y)) :=
    generateFrom_generateSetAlgebra_eq.trans generateFrom_countableGeneratingSet
  have hc : D.Countable := countable_generateSetAlgebra countable_countableGeneratingSet
  letI : Countable D := hc.to_subtype
  have sets (s : D) : MeasurableSet s.val := by
    apply gen.le _
    exact measurableSet_generateFrom s.property
  have piD : IsPiSystem D := fun _ hs _ ht _ => alg.inter_mem hs ht
  let Z := (I → U) × (D → ℝ≥0∞)
  let F : Q → Z := fun q => (fun i => e i q,fun s => ξ q s.val)
  have mf : Measurable[H] F := (measurable_pi_lambda _ me).prodMk
    (measurable_pi_lambda _ fun s => (Measure.measurable_coe (sets s)).comp mx)
  have emb : MeasurableEmbedding (mapNatBool Z) :=
    (measurable_mapNatBool _).measurableEmbedding (injective_mapNatBool _)
  let C := mapNatBool Z ∘ F
  have read : Measurable[MeasurableSpace.comap C inferInstance] F :=
    emb.measurable_comp_iff.mp (Measurable.of_comap_le le_rfl)
  refine ⟨C,emb.measurable.comp mf,fun i => (measurable_pi_apply i).comp read.fst,?_⟩
  letI : ∀ q : Q, IsProbabilityMeasure (ξ q) := fun q => inferInstance
  exact Measurable.measure_of_isPiSystem_of_isProbabilityMeasure gen.symm piD
    (fun s hs => (measurable_pi_apply (⟨s,hs⟩ : D)).comp read.snd)

namespace Saturation.Inverse.Ordered.Axis
variable {I : Type} {S : Scheme} {D : Layout S I} (B : Obj D)
  {d : (B.val.base.L 0).X → ℕ → Bool}

theorem row_code (hd : FactorCode (B.val.base.L 0).μ (B.val.base.L 0).H d) :
    ∃ C : (B.val.base.L 1).X → ℕ → Bool, Measurable[(B.val.base.L 1).H] C ∧
      (∀ i, Measurable[MeasurableSpace.comap C inferInstance] (lower B i d)) ∧
      Measurable[MeasurableSpace.comap C inferInstance] ⇑(joint B 0) := by
  refine Profiles.code_exists (joint B 0) (fun i => lower B i d) (B.val.base.L 1).H (fun i => hd.measurable.comp
    (Measurable.of_comap_le (B.property.restrictParam (D.last 0 i)))) ?_
  have h : ⇑(joint B 0) = fun q =>
      (condExpKernel (B.val.base.L 1).μ (B.val.base.L 1).H q).map (slots B 0) :=
    funext (joint_map B 0)
  rw [h]
  exact (Measure.measurable_map _ (slots_meas B 0)).comp
    (condExpKernel (B.val.base.L 1).μ (B.val.base.L 1).H).measurable

end Saturation.Inverse.Ordered.Axis
end Dynamics.JointRotation.Join
