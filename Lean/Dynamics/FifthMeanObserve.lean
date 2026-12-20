import Dynamics.FifthMeanPrefix

/-! # Observations by faces and observations by vertices coincide -/
open MeasureTheory Filter Topology TopologicalSpace ProbabilityTheory
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Saturation.Inverse.Ordered
open Dynamics.JointRotation.Join.Ordered
open Dynamics.JointRotation.Join.Ordered.Regression
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 1024
variable {ι X K α : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X}
  [IsProbabilityMeasure μ] {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ}
  [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K] [CompactSpace K]
  [MetrizableSpace K] [SecondCountableTopology K] {code : X → K}
  {u : Ultrafilter ℕ} {s : Finset (Slots ι)} {n k : ℕ}
attribute [local instance high] labelMeas labelBorel labelCompact labelMetric

namespace Data
variable (A : Data μ U ρ code u s)

/-- The label together with the states of a collection of full faces. -/
def inspect (f : α → Cut (Slots ι) n k) : Field A.ground.diagram n :=
  .sup .label (.all fun a => .pull (f a,1) .full)

def positions (f : α → Cut (Slots ι) n k) : Set (Fin n → Slots ι) :=
  {v | ∃ a w, (f a).insert w = v}

theorem inspect_le (f : α → Cut (Slots ι) n k) (H : MeasurableSpace (State ι K n)) :
    (A.inspect f).read A.raw ≤ H ↔
      Measurable[H] (Prod.fst : State ι K n → Label ι K n) ∧
      ∀ a w, Measurable[H] (fun x : State ι K n => x.2 ((f a).insert w)) := by
  let M := fun a => (stateField (K := K) (ι := ι) k).comap (A.face (f a) 1)
  change globals _ _ ⊔ ⨆ a, M a ≤ H ↔ _
  rw [sup_le_iff,iSup_le_iff]
  constructor
  · rintro ⟨h₁,h₂⟩
    refine ⟨Measurable.of_comap_le h₁,fun a w => ?_⟩
    have h : Measurable[H] (A.face (f a) 1) := Measurable.of_comap_le (h₂ a)
    have p := (measurable_pi_apply w).comp h.snd
    simpa only [face,map_one,Prod.map,select,Function.comp_def,diagonal,Equiv.Perm.one_apply] using p
  · rintro ⟨h₁,h₂⟩
    refine ⟨h₁.comap_le,fun a => ?_⟩
    have h : Measurable[H] (A.face (f a) 1) := by
      unfold face
      rw [map_one]
      exact ((A.labels (f a)).measurable.comp h₁).prodMk (measurable_pi_lambda _ (h₂ a))
    exact h.comap_le

theorem inspect_read (f : α → Cut (Slots ι) n k) :
    (A.inspect f).read A.raw =
      MeasurableSpace.comap (observedRow (K := K) (positions f)) inferInstance := by
  let r := observedRow (K := K) (positions f)
  refine le_antisymm ((A.inspect_le _ _).mpr ?_) (measurable_iff_comap_le.mp ?_)
  · have h : Measurable[MeasurableSpace.comap r inferInstance] r := Measurable.of_comap_le le_rfl
    exact ⟨h.fst,fun a w => (measurable_pi_apply (⟨_,a,w,rfl⟩ : positions f)).comp h.snd⟩
  · obtain ⟨h₁,h₂⟩ := (A.inspect_le f _).mp le_rfl
    letI : MeasurableSpace (State ι K n) := (A.inspect f).read A.raw
    refine h₁.prodMk (measurable_pi_lambda _ fun v => ?_)
    obtain ⟨a,w,h⟩ := v.property
    change Measurable[(A.inspect f).read A.raw] (fun x : State ι K n => x.2 v.val)
    rw [← h]
    exact h₂ a w

theorem inspect_prefix (f : α → Cut (Slots ι) n k) (g : α → Cut (Slots ι) (1+n) (k+1))
    (rel : ∀ a c w, (g a).insert ((Cut.first k c).insert w) =
      cat (fun _ : Fin 1 => c) n ((f a).insert w)) :
    (A.inspect g).read A.raw =
      MeasurableSpace.comap (Regression.observed (K := K) 1 (positions f)) inferInstance := by
  let r := Regression.observed (K := K) 1 (positions f)
  refine le_antisymm ((A.inspect_le _ _).mpr ?_) (measurable_iff_comap_le.mp ?_)
  · have h : Measurable[MeasurableSpace.comap r inferInstance] r := Measurable.of_comap_le le_rfl
    refine ⟨h.fst, fun a v => ?_⟩
    obtain ⟨c,w,rfl⟩ := Cut.first_surj k v
    rw [rel]
    exact (measurable_pi_apply (⟨_,a,w,rfl⟩ : positions f)).comp
      ((measurable_pi_apply (fun _ : Fin 1 => c)).comp h.snd)
  · obtain ⟨h₁,h₂⟩ := (A.inspect_le g _).mp le_rfl
    letI : MeasurableSpace (State ι K (1+n)) := (A.inspect g).read A.raw
    refine h₁.prodMk (measurable_pi_lambda _ fun z => measurable_pi_lambda _ fun v => ?_)
    obtain ⟨a,w,h⟩ := v.property
    have ez : (fun _ : Fin 1 => z 0) = z := funext fun _ => congrArg z (Subsingleton.elim _ _)
    have t := h₂ a ((Cut.first k (z 0)).insert w)
    rw [rel,ez,h] at t
    exact t

end Data
end Dynamics.JointRotation.Join.Saturation.Inverse.Ordered
