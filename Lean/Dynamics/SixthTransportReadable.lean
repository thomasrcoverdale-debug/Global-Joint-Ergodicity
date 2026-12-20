import Dynamics.SixthTransportProjected
/-! # Choosing the local code to read the centering factor exactly -/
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
open Diagonal Saturation.Inverse.Relative

theorem extend_code {Y : Type} {H : MeasurableSpace Y} [m : MeasurableSpace Y]
    [MeasurableSpace.CountablyGenerated Y] (σ : Measure Y) [IsFiniteMeasure σ] (le : H ≤ m)
    {p : Y → ℕ → Bool} (hp : Measurable[H] p) :
    ∃ d : Y → ℕ → Bool, FactorCode σ H d ∧ Measurable[MeasurableSpace.comap d inferInstance] p := by
  obtain ⟨c,hc⟩ := exists_factorCode σ le
  let d := fun y : Y => fun n : ℕ => if n % 2 = 0 then c y (n / 2) else p y (n / 2)
  have md : Measurable[H] d := by
    have mc : Measurable[H] c := hc.measurable
    letI : MeasurableSpace Y := H
    refine measurable_pi_lambda _ fun n => ?_
    dsimp [d]
    split
    · exact (measurable_pi_apply (n / 2)).comp mc
    · exact (measurable_pi_apply (n / 2)).comp hp
  have rd : Measurable[MeasurableSpace.comap d inferInstance] d := Measurable.of_comap_le le_rfl
  have rc : Measurable[MeasurableSpace.comap d inferInstance] c := by
    letI : MeasurableSpace Y := MeasurableSpace.comap d inferInstance
    refine measurable_pi_lambda _ fun n => ?_
    have e : (fun y => c y n) = fun y => d y (2*n) := by funext y; simp [d]
    rw [e]
    exact (measurable_pi_apply (2*n)).comp rd
  refine ⟨d,⟨le,md,?_⟩,?_⟩
  · intro s hs
    obtain ⟨t,ht,he⟩ := hc.events s hs
    exact ⟨t,rc.comap_le _ ht,he⟩
  · letI : MeasurableSpace Y := MeasurableSpace.comap d inferInstance
    refine measurable_pi_lambda _ fun n => ?_
    have e : (fun y => p y n) = fun y => d y (2*n+1) := by
      funext y
      have h1 : (2*n+1)%2 ≠ 0 := by omega
      have h2 : (2*n+1)/2 = n := by omega
      simp only [d,if_neg h1,h2]
    rw [e]
    exact (measurable_pi_apply (2*n+1)).comp rd

namespace Obstruction
variable {o : Obstruction μ U ρ} [CompactSpace (Metric.closedBall (0:ℂ) o.R)]
  (A : Data μ U ρ (encode U o.hb) o.u o.s)
  (B : Obj A.layout)

theorem exists_readable (extn : Nonempty (Map A.raw B.val))
    (gen : A.gen = modelTime U o.R o.index) :
    ∃ (d : (B.val.base.L 0).X → ℕ → Bool) (r : Model U o.R → ℕ → Bool),
      FactorCode (B.val.base.L 0).μ (B.val.base.L 0).H d ∧
      FactorCode (μ.map (encode U o.hb)) (centerField o) r ∧
      Measurable[MeasurableSpace.comap d inferInstance,MeasurableSpace.comap r inferInstance]
        (A.originalZero B) := by
  obtain ⟨u⟩ := extn
  haveI : IsProbabilityMeasure (μ.map (encode U o.hb)) := isProbabilityMeasure_map o.hc.aemeasurable
  obtain ⟨r,hr⟩ := exists_factorCode (μ.map (encode U o.hb)) (show centerField o ≤ _ from distalField_le _ _)
  have hm : Measurable[(B.val.base.L 0).H,centerField o] (A.originalZero B) := by
    have hp : Measurable[parameters (A.σ 0) A.gen,distalField (μ.map (encode U o.hb)) A.gen]
        (Data.root (ι := ι) (K := Model U o.R)) :=
      Measurable.of_comap_le (distalField_comap_le (T := stateAction ι 0 A.gen)
        A.root_pres A.gen_pres (fun _ => rfl))
    have eq : B.val.base.observe 0 = (u.arrow.proj 0).map := funext fun w => (u.arrow.obs 0 w).symm
    unfold centerField Data.originalZero
    rw [← gen,eq]
    exact hp.comp (u.arrow.proj 0).field
  obtain ⟨d,hd,e⟩ := extend_code (B.val.base.L 0).μ (B.val.base.L 0).sub (hr.measurable.comp hm)
  refine ⟨d,r,hd,hr,Measurable.of_comap_le ?_⟩
  rw [MeasurableSpace.comap_comp]
  exact e.comap_le

end Obstruction
end Dynamics.JointRotation.Join
