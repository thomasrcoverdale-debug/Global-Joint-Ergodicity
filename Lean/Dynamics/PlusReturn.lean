import Dynamics.PlusChoose

/-! # Projected return and matched profiles for the same dictionary -/
open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join
open Plane.Shared Saturation Saturation.Inverse Saturation.Inverse.Ordered Ordered Ordered.Regression
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 2200
attribute [local instance high] Ordered.labelMeas Ordered.labelBorel Ordered.labelCompact Ordered.labelMetric
variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X}
  [IsProbabilityMeasure μ] {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ}
open Profiles
open scoped InnerProductSpace
open Diagonal Saturation.Inverse.Relative LocalChart
namespace Single.Failure
variable {moving : Set ι}
variable {o : Failure μ U ρ moving} [CompactSpace (Metric.closedBall (0:ℂ) o.R)]
  (A : Data μ U ρ (encode U o.hb) o.u o.s)
  (B : Obj A.layout)

variable [Nonempty (B.val.base.L 0).X] [Nonempty (B.val.base.L 1).X]

def ProfiledReturn (d : (B.val.base.L 0).X → ℕ → Bool) : Prop :=
  ∃ (c : (B.val.base.L 0).X → ℕ → Bool) (b : (B.val.base.L 1).X → ℕ → Bool)
    (L : Index o.s → (B.val.base.L 0).X → ℂ), ∃ F E W,
    FactorCode (B.val.base.L 0).μ (B.val.label 0) c ∧
    FactorCode (B.val.base.L 1).μ (B.val.label 1) b ∧
    Axis.labels B d L F E W ∧
    (∀ l : o.s, Axis.Matched B l d c b L F W) ∧
    ∀ T : (B.val.base.L 1).X → Prop, (∀ᵐ y ∂(B.val.base.L 1).μ, T y) →
      ReturnWith A B d (presence (A.globalLaw B 1) W) (sections d L F) T

variable {d : (B.val.base.L 0).X → ℕ → Bool}
theorem profile_return (extn : Nonempty (Map A.raw B.val))
    (gen : A.gen = modelTime U o.R o.i)
    (erg : ∀ i, Ergodic (U i) μ) (inv : ∀ i, Measurable ⇑(U i)⁻¹)
    (pure : Projected μ U ρ moving)
    (hd : FactorCode (B.val.base.L 0).μ (B.val.base.L 0).H d)
    {r : Model U o.R → ℕ → Bool} (hr : FactorCode (μ.map (encode U o.hb)) (centerField o) r)
    (hdx : Measurable[MeasurableSpace.comap d inferInstance,MeasurableSpace.comap r inferInstance]
      (A.originalZero B))
    (sat : Rich A.layout B) : ProfiledReturn A B d := by
  obtain ⟨c,hc⟩ := exists_factorCode (B.val.base.L 0).μ (B.val.sub 0)
  obtain ⟨b,hb⟩ := exists_factorCode (B.val.base.L 1).μ (B.val.sub 1)
  have card : 3 ≤ Fintype.card o.s := by simpa using o.minimal.2.1
  have ok (i : o.s) := A.legal_empty i.property
  obtain ⟨L,F,E,W,lab,hp,hn⟩ := A.axis.local_names B sat A.closed ok card hd
  have sys := A.axis.draw_system B sat A.closed ok card hd
  obtain ⟨bm,orth,normal⟩ := Dictionary.sections_valid sys lab.1
  let P := presence (A.globalLaw B 1) W
  let χ := sections d L F
  have ident (i : o.s) : ∃ j, P j = Set.univ ∧ χ i j = fun _ => 1 :=
    ⟨none,rfl,rfl⟩
  have ae := names_transfer A B hd (P := P) (χ := χ) hp bm ident orth normal hn

  refine ⟨c,b,L,F,E,W,hc,hb,lab,fun l => ?_,?_⟩
  · exact A.axis.matched_profiles B l sat A.closed ok card hd hc hb lab
      (fun _ _ => rfl) (fun _ _ => rfl)
  · exact return_with A B extn gen erg inv pure hd hr hdx (rich_responses A B sat hd) ae

end Single.Failure
end Dynamics.JointRotation.Join
