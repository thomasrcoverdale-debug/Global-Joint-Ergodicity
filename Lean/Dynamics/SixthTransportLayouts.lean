import Dynamics.SixthTransportEvents
import Dynamics.SixthTransportRaw

/-! # Actions and actual layouts on the saturated conditional laws -/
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

namespace Saturation.Inverse.Ordered.Data
variable {K : Type} [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K] [CompactSpace K]
  [MetrizableSpace K] [SecondCountableTopology K] {code : X → K}
  {u : Ultrafilter ℕ} {s : Finset (Slots ι)} (A : Data μ U ρ code u s)
  (B : Obj A.layout)

def rawArray (n : ℕ) (w : (B.val.base.L n).X) : Cube ι K n :=
  (B.val.base.observe n w : State ι K n).2

theorem global_array (n : ℕ) :
    ∀ᵐ w ∂(B.val.base.L n).μ, MeasurePreserving (A.rawArray B n)
      (A.globalLaw B n w) (A.rawLabel B n w).toMeasure := by
  letI : MetricSpace K := metrizableSpaceMetric K
  letI : StandardBorelSpace (State ι K n) := array_standard
  letI : StandardBorelSpace (Label ι K n) := inferInstance
  have hp : MeasurePreserving (B.val.base.observe n)
      (B.val.base.L n).μ (Dynamics.JointRotation.Join.Ordered.initial (A.σ n)) :=
    B.val.base.original n
  have h := Relative.kernel_of_regression (B.val.sub _) globals_le hp (A.global_regression B)
  filter_upwards [h,hp.quasiMeasurePreserving.ae
    (conditioned_draw (A.σ n) Dynamics.JointRotation.Join.Ordered.draw)] with w hw htw
  exact htw.comp hw

theorem global_original :
    ∀ᵐ w ∂(B.val.base.L 0).μ, MeasurePreserving (A.originalZero B)
      (A.globalLaw B 0 w) (μ.map code) := by
  filter_upwards [A.global_array B 0,(A.rawLabel_pres B 0).quasiMeasurePreserving.ae
    ((A.dist 0).layouts A.co A.translate s)] with w h hw
  exact (hw.2 Fin.elim0).1.comp h

/-- The conditional state law at the shared base label. -/
def bottom (w : (B.val.base.L 1).X) : Measure (B.val.base.L 0).X :=
  A.globalLaw B 0 (B.val.base.face (A.layout.last 0 A.ref) w)

instance (w : (B.val.base.L 1).X) : IsProbabilityMeasure (A.bottom B w) := by
  unfold bottom
  infer_instance

theorem global_sides :
    ∀ᵐ w ∂(B.val.base.L 1).μ, Sides (A.bottom B w) (A.joined B w) := by
  apply ae_all_iff.mpr
  intro i
  let f := A.layout.last 0 i.val
  let r := A.layout.last 0 A.ref
  have eq : A.layout.sameLabel f r := rfl
  filter_upwards [level_face B f] with w hw
  change ((A.globalLaw B 1 w).map (slots B 0)).map (fun v => v i) = A.bottom B w
  refine (Measure.map_map (measurable_pi_apply (⟨i.val,i.property⟩ : A.layout.support)) (slots_meas B 0)).trans ?_
  exact hw.map_eq.trans (level_agrees B f r eq w)

def translateZero (a : PairTimes ι) (j : s) : (B.val.base.L 0).X → (B.val.base.L 0).X :=
  B.val.base.face (i := 0) (j := 0) (Cut.identity 0, move U a j.val)

theorem global_translate :
    ∀ᵐ w ∂(B.val.base.L 0).μ, ∀ a j, MeasurePreserving (A.translateZero B a j)
      (A.globalLaw B 0 w) (A.globalLaw B 0 w) := by
  refine ae_all_iff.mpr (fun a => ae_all_iff.mpr (fun j => ?_))
  let f : A.ground.diagram.edge 0 0 := (Cut.identity 0,move U a j.val)
  have eq : A.layout.sameLabel f (A.ground.diagram.id 0) := rfl
  filter_upwards [level_face B f] with w hw
  have e := level_agrees B f (A.ground.diagram.id 0) eq w
  rw [B.val.base.refl] at e
  exact ⟨hw.measurable,hw.map_eq.trans e⟩

theorem translated_original (a : PairTimes ι) (j : s) (y : (B.val.base.L 0).X) :
    A.originalZero B (A.translateZero B a j y) = A.action (move U a j.val) (A.originalZero B y) := by
  have h := B.property.original (i := 0) (j := 0) (Cut.identity 0,move U a j.val) y
  unfold originalZero translateZero
  rw [← h]
  change A.action (move U a j.val)
      ((B.val.base.observe 0 y : State ι K 0).2 ((Cut.identity 0).insert Fin.elim0)) = _
  rw [Cut.identity_insert]
  rfl

theorem translated_layouts (ν : Measure (B.val.base.L 0).X)
    (hx : MeasurePreserving (A.originalZero B) ν (μ.map code)) (a : PairTimes ι) :
    MeasurePreserving (fun y j => A.originalZero B (A.translateZero B a j y)) ν
      (keep s (pointLaw A.hu A.hc a)).toMeasure := by
  let f := fun z : K => fun j : s => A.action (move U a j.val) z
  have hf : Measurable f := measurable_pi_lambda _ fun j => (A.cont _).measurable
  have eq : (fun y j => A.originalZero B (A.translateZero B a j y)) = f ∘ A.originalZero B :=
    funext fun y => funext fun j => A.translated_original B a j y
  rw [eq]
  refine ⟨hf.comp hx.measurable,?_⟩
  change ν.map (f ∘ A.originalZero B) = Measure.map (fun y : Slots ι → K => fun i : s => y i.val)
    (μ.map (Join.observed U code a))
  rw [← Measure.map_map hf hx.measurable,hx.map_eq,Measure.map_map hf A.hc,
    Measure.map_map (measurable_pi_lambda _ fun _ => measurable_pi_apply _) (observed_meas A.hu A.hc a)]
  apply congrArg (Measure.map · μ)
  funext t i
  exact (A.equiv _ t).symm.trans (congrArg code (move_apply a i.val t))

end Saturation.Inverse.Ordered.Data
end Dynamics.JointRotation.Join
