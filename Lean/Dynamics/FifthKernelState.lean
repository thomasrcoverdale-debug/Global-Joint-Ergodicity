import Dynamics.FifthKernelFactor
import Dynamics.FifthMeanPrefix
import Dynamics.FourthSquare

/-! # The original conditional law on the level-zero extension
The projection is the unique level-zero vertex, after forgetting all
enlarged coordinates and the original graph label. -/
open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Saturation.Inverse.Ordered.Data
open Dynamics.JointRotation.Join.Ordered
open Relative
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 1024

variable {ι X K : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X}
  [IsProbabilityMeasure μ] {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ}
  [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K] [CompactSpace K]
  [MetrizableSpace K] [SecondCountableTopology K] {code : X → K}
  {u : Ultrafilter ℕ} {s : Finset (Slots ι)} (A : Data μ U ρ code u s)

attribute [local instance high] labelMeas labelBorel labelCompact labelMetric

def root (x : State ι K 0) : K := x.2 Fin.elim0

theorem root_pres :
    MeasurePreserving root (Dynamics.JointRotation.Join.Ordered.initial (A.σ 0)) (μ.map code) := by
  have hm : Measurable (root (ι := ι) (K := K)) :=
    (measurable_pi_apply Fin.elim0).comp measurable_snd
  refine ⟨hm,?_⟩
  ext t ht
  rw [Measure.map_apply hm ht,Dynamics.JointRotation.Join.Ordered.initial,Measure.compProd_apply (hm ht)]
  refine Eq.trans (b := ∫⁻ _θ, μ.map code t ∂A.σ 0) ?_ (by simp)
  apply lintegral_congr_ae
  filter_upwards [(A.dist 0).layouts A.co A.translate s] with θ h
  have hp := (h.2 Fin.elim0).1
  exact hp.measure_preimage ht.nullMeasurableSet

omit [MetrizableSpace K] [CompactSpace K] in
theorem gen_pres : Pres (μ.map code) A.gen := by
  intro z
  have ms := (A.continuous_power z).measurable
  have eq : ⇑(A.gen ^ z) ∘ code = code ∘ ⇑(U A.chosen ^ z) :=
    funext fun x => (A.encoded_power z x).symm
  exact ⟨ms,by rw [Measure.map_map ms A.hc,eq,
    ← Measure.map_map A.hc (A.hu _ z).measurable,(A.hu _ z).map_eq]⟩

variable (B : Obj A.layout)

def originalZero (y : (B.val.base.L 0).X) : K :=
  root (ι := ι) (K := K) (B.val.base.observe 0 y)

theorem originalZero_pres :
    MeasurePreserving (A.originalZero B) (B.val.base.L 0).μ (μ.map code) :=
  A.root_pres.comp (B.val.base.original 0)

theorem originalZero_regression (f : K → ℝ) (hm : StronglyMeasurable f)
    (hb : ∃ b : ℝ, ∀ y, ‖f y‖ ≤ b) :
    (B.val.base.L 0).μ[f ∘ A.originalZero B | (B.val.base.L 0).H] =ᵐ[(B.val.base.L 0).μ]
      ((μ.map code)[f | distalField (μ.map code) A.gen]) ∘ A.originalZero B := by
  letI : MetricSpace K := metrizableSpaceMetric K
  haveI : StandardBorelSpace K := inferInstance
  haveI : StandardBorelSpace (State ι K 0) := array_standard
  haveI : IsProbabilityMeasure (μ.map code) := isProbabilityMeasure_map A.hc.aemeasurable
  have ht := (A.dist 0).pres_state A.co A.chosen A.gen A.continuous_power A.encoded_power
  have h := distal_factor_regression ht A.gen_pres A.root_pres (fun _ => rfl) f hm hb
  have r := A.zero_regression B (f ∘ root)
    (hm.comp_measurable A.root_pres.measurable) (hb.imp fun _ h _ => h _)
  exact r.trans ((B.val.base.original 0).quasiMeasurePreserving.ae_eq h)

theorem originalZero_kernel [StandardBorelSpace K] [IsProbabilityMeasure (μ.map code)] :
    ∀ᵐ y ∂(B.val.base.L 0).μ, MeasurePreserving (A.originalZero B)
      (condExpKernel (B.val.base.L 0).μ (B.val.base.L 0).H y)
      (condExpKernel (μ.map code) (distalField (μ.map code) A.gen) (A.originalZero B y)) :=
  kernel_of_regression (B.val.base.L 0).sub (distalField_le _ _) (A.originalZero_pres B)
    (A.originalZero_regression B)

def timeZero (n : ℕ) : (B.val.base.L 0).X → (B.val.base.L 0).X :=
  B.val.base.face (i := 0) (j := 0) (Cut.identity 0, (generator U A.chosen)^n)

theorem originalZero_time (n : ℕ) (y : (B.val.base.L 0).X) :
    A.originalZero B (A.timeZero B n y) = A.gen^[n] (A.originalZero B y) := by
  have h := B.property.original (i := 0) (j := 0)
    (Cut.identity 0,(generator U A.chosen)^n) y
  unfold originalZero timeZero
  rw [← h]
  change A.action ((generator U A.chosen)^n)
      ((B.val.base.observe 0 y : State ι K 0).2 ((Cut.identity 0).insert Fin.elim0)) = _
  rw [Cut.identity_insert,map_pow,Equiv.Perm.coe_pow]
  rfl

end Dynamics.JointRotation.Join.Saturation.Inverse.Ordered.Data
