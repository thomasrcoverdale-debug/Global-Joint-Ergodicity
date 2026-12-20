import Dynamics.SixthSignalSquare
import Dynamics.SixthTransportRaw

/-! # Regression of one level-zero slot given another slot's parameter
Use the lower product law of a proper pair. Only the first slot is
refined from the shared global label to a local parameter. -/
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Saturation.Inverse.Ordered
open Plane.Shared
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 1800

theorem second_of_pair {I Ω : Type} [Fintype I] {P T : MeasurableSpace Ω}
    {R : I → MeasurableSpace Ω} [m : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (law : ProductLaw μ P R (fun _ => P))
    (hr : ∀ k, R k ≤ m) (pr : ∀ k, P ≤ R k)
    {i j : I} (ne : i ≠ j) (pt : P ≤ T) (tr : T ≤ R i)
    (g : Ω → ℝ) (mg : StronglyMeasurable[R j] g) (bg : ∃ b : ℝ, ∀ x, ‖g x‖ ≤ b) :
    μ[g|T] =ᵐ[μ] μ[g|P] := by
  let K := fun k => if k = i then T else P
  have pk (k) : P ≤ K k := by unfold K; split; exact pt; exact le_rfl
  have kr (k) : K k ≤ R k := by
    by_cases h : k = i
    · subst k; simpa only [K,if_true] using tr
    · simpa only [K,if_neg h] using pr k
  have hk : P ⊔ ⨆ k, K k = T := by
    refine le_antisymm (sup_le pt (iSup_le fun k => ?_)) ?_
    · unfold K; split; exact le_rfl; exact pt
    · have sub := (le_iSup K i).trans (le_sup_right (a := P))
      simpa only [K,if_true] using sub
  have hp := (pr i).trans (hr i)
  have h := one_test (law.refine_planes hp hr pk kr) (fun k => (kr k).trans (hr k)) j g mg bg
  rw [hk,show K j = P by simp [K,ne.symm]] at h
  exact h

namespace Axis
variable {I : Type} {S : Scheme} {D : Layout S I} (B : Obj D)

theorem pair_kernel (card : 3 ≤ Fintype.card D.support) (i j : D.support) (ne : i ≠ j) :
    ∀ᵐ p ∂(B.val.base.L 1).μ,
      MeasurePreserving (B.val.base.face (D.last 0 j))
        (condExpKernel (B.val.base.L 1).μ
          ((B.val.base.L 0).H.comap (B.val.base.face (D.last 0 i))) p)
        (condExpKernel (B.val.base.L 0).μ (B.val.label 0) (slots B 0 p j)) := by
  let J : Finset I := {i.val,j.val}
  have sub : J ⊂ D.support := by
    refine ⟨insert_subset i.property (singleton_subset_iff.mpr j.property),?_⟩
    intro bad
    have le := card_le_card bad
    have bound : J.card ≤ 2 := (card_insert_le _ _).trans (by simp)
    rw [Fintype.card_coe] at card
    omega
  let x : J := ⟨i.val,by simp [J]⟩
  let y : J := ⟨j.val,by simp [J]⟩
  have xy : x ≠ y := fun h => ne (Subtype.ext (congrArg (fun z : J => z.val) h))
  let P := (D.earlier 0).read B.val
  let R := fun k : J => (B.val.base.L 0).m.comap (B.val.base.face (D.last 0 k))
  let T := (B.val.base.L 0).H.comap (B.val.base.face (D.last 0 i))
  letI : MeasurableSpace (B.val.base.L 1).X := (B.val.base.L 1).m
  have law : ProductLaw (B.val.base.L 1).μ P R (fun _ => P) := by
    have h := B.property.lower 0 J sub
    simp_rw [B.property.common] at h
    exact h
  have hr (k) : R k ≤ (B.val.base.L 1).m := (B.val.base.preserve (D.last 0 k)).measurable.comap_le
  have pr (k : J) : P ≤ R k := by
    unfold P
    rw [← B.property.common 0 k]
    exact MeasurableSpace.comap_mono (B.val.sub 0)
  have pt : P ≤ T := by
    unfold P
    rw [← B.property.common 0 i]
    exact MeasurableSpace.comap_mono (B.property.included _)
  have tr : T ≤ R x := MeasurableSpace.comap_mono (B.val.base.L _).sub
  have mp := B.val.base.preserve (D.last 0 j)
  apply Relative.kernel_of_regression (tr.trans (hr x)) (B.val.sub 0) mp
  intro g hg bg
  have e := second_of_pair law hr pr xy pt tr (g ∘ B.val.base.face (D.last 0 j))
    (hg.comp_measurable (Measurable.of_comap_le le_rfl)) (bg.imp fun _ h _ => h _)
  unfold P at e
  rw [← B.property.common 0 j] at e
  obtain ⟨b,hb⟩ := bg
  exact e.trans (transfer_ce (B := B.val.base.L 0) mp (B.val.sub _)
    ((integrable_const b).mono' hg.aestronglyMeasurable (ae_of_all _ hb)))

end Axis
end Dynamics.JointRotation.Join.Saturation.Inverse.Ordered
