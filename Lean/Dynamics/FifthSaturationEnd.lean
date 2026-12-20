import Dynamics.FifthSaturationGround
import Dynamics.AdvanceBridge

/-! From a minimal obstruction to an actual ordered saturated object,
simultaneously on all levels, with legal rolls. -/

open MeasureTheory Filter Topology TopologicalSpace ProbabilityTheory
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join
open Ordered Saturation.Inverse.Ordered
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 1024

variable {ι X : Type} [Fintype ι] [MeasurableSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ}

attribute [local instance high] labelMeas labelBorel labelCompact labelMetric

namespace Obstruction

def index (o : Obstruction μ U ρ) : ι := Sum.elim id id o.i

theorem use_index (o : Obstruction μ U ρ) : useMap U o.i = U o.index := by
  unfold index
  cases o.i <;> rfl

/-- The generator used for the canonical maximal distal parameter at
every level is the generator of the marked slot. -/
theorem saturated_rolls (o : Obstruction μ U ρ) (hl : ∀ k, Law (ρ k))
    (co : ∀ i j, Commute (U i) (U j)) :
    letI : CompactSpace (Metric.closedBall (0:ℂ) o.R) :=
      isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    ∃ (A : Data μ U ρ (encode U o.hb) o.u o.s) (B : Obj A.layout),
      A.ref = o.i ∧ A.chosen = o.index ∧ A.gen = modelTime U o.R o.index ∧
      Nonempty (Map A.raw B.val) ∧ Saturated A.layout B ∧
      ∀ R c, Axis.Legal A.layout R c → Admissible A.layout (A.axis.rolled B R c) := by
  letI : CompactSpace (Metric.closedBall (0:ℂ) o.R) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  obtain ⟨σ,hσ⟩ := distributions o.hu o.hc hl o.u
  let A : Data μ U ρ (encode U o.hb) o.u o.s :=
    { hu := o.hu, hc := o.hc, hl := hl, co := co, bad := o.minimal,
      σ := σ, dist := hσ, action := observationAction U o.R,
      cont := fun g => shift_cont g, equiv := fun g x => enc_shift o.hb g x,
      chosen := o.index, ref := o.i }
  obtain ⟨B,e,sat,roll⟩ := A.saturation
  exact ⟨A,B,rfl,rfl,rfl,e,sat,roll⟩
end Obstruction

namespace Saturation.Inverse.Ordered.Data
variable {K : Type} [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K] [CompactSpace K]
  [MetrizableSpace K] [SecondCountableTopology K] {code : X → K}
  {u : Ultrafilter ℕ} {s : Finset (Slots ι)} {i : ℕ}
  (A : Data μ U ρ code u s)

/-- Full original-coordinate laws, tested by arbitrary bounded real
functions of both the original label and original array. -/
def globalTests : A.ground.Tests := fun {i} H F K =>
  H = Field.label ∧ StronglyMeasurable F ∧ (∃ b : ℝ, ∀ x, ‖F x‖ ≤ b) ∧
    (Dynamics.JointRotation.Join.Ordered.initial (A.σ i))[F | globals _ _] =ᵐ[Dynamics.JointRotation.Join.Ordered.initial (A.σ i)] K

theorem global_valid : A.Valid A.globalTests := by
  intro i H F L h
  have good : A.globalTests H F L := by
    induction h with
    | base _ _ _ h => exact h
    | @step i H F L _ R c ih =>
      obtain ⟨rfl,hm,hb,he⟩ := ih
      let f := Cut.first i c
      have hp := A.preserve f 1
      have hsub : (globals _ _).comap (A.face f 1) ≤ stateField (K := K) (ι := ι) (i+1) :=
        (MeasurableSpace.comap_mono globals_le).trans hp.measurable.comap_le
      have hi : Integrable F (Dynamics.JointRotation.Join.Ordered.initial (A.σ i)) := by
        obtain ⟨b,hb⟩ := hb
        exact (integrable_const (μ := (A.levels i).μ) b).mono' hm.aestronglyMeasurable (ae_of_all _ hb)
      have hb' : ∃ b : ℝ, ∀ x, ‖(F ∘ A.face f 1) x‖ ≤ b :=
        hb.imp fun _ h x => h _
      refine ⟨rfl,hm.comp_measurable hp.measurable,hb',?_⟩
      exact (one_test (A.face_law f 1) (fun _ => hsub) () (F ∘ A.face f 1)
        (hm.comp_measurable (Measurable.of_comap_le le_rfl)) hb').trans
        ((transfer_ce (B := A.levels i) hp globals_le hi).trans
          (hp.quasiMeasurePreserving.ae_eq he))
  obtain ⟨rfl,_,_,he⟩ := good
  exact fun _ => he

theorem global_regression (B : Obj A.layout) (F : State ι K i → ℝ)
    (hm : StronglyMeasurable F) (hb : ∃ b : ℝ, ∀ x, ‖F x‖ ≤ b) :
    (B.val.base.L i).μ[F ∘ B.val.base.observe i | B.val.label i] =ᵐ[(B.val.base.L i).μ]
      ((Dynamics.JointRotation.Join.Ordered.initial (A.σ i))[F | globals _ _]) ∘ B.val.base.observe i := by
  have h : A.globalTests (i := i) Field.label F ((Dynamics.JointRotation.Join.Ordered.initial (A.σ i))[F | globals _ _]) :=
    ⟨rfl,hm,hb,EventuallyEq.rfl⟩
  obtain ⟨b,hb⟩ := hb
  exact B.property.regression Field.label _ _ (A.valid_mem A.global_valid h)
    ((integrable_const b).mono' hm.aestronglyMeasurable (ae_of_all _ hb))

theorem zero_regression (B : Obj A.layout) (F : State ι K 0 → ℝ)
    (hm : StronglyMeasurable F) (hb : ∃ b : ℝ, ∀ x, ‖F x‖ ≤ b) :
    (B.val.base.L 0).μ[F ∘ B.val.base.observe 0 | (B.val.base.L 0).H] =ᵐ[(B.val.base.L 0).μ]
      ((Dynamics.JointRotation.Join.Ordered.initial (A.σ 0))[F | parameters (A.σ 0) A.gen]) ∘ B.val.base.observe 0 := by
  have h : A.layout.fixed (i := 0) Field.param F
      ((Dynamics.JointRotation.Join.Ordered.initial (A.σ 0))[F | parameters (A.σ 0) A.gen]) :=
    Or.inr ⟨rfl,rfl,hm,hb,EventuallyEq.rfl⟩
  obtain ⟨b,hb⟩ := hb
  exact B.property.regression Field.param _ _ h
    ((integrable_const b).mono' hm.aestronglyMeasurable (ae_of_all _ hb))

end Saturation.Inverse.Ordered.Data
end Dynamics.JointRotation.Join
