import Dynamics.SixthDiagonalSample
import Dynamics.FifthColumnLaw

/-! # Two coded columns over the full horizontal row and common label -/
open MeasureTheory ProbabilityTheory Filter Finset
open Dynamics.JointRotation.Plane.Shared
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Saturation.Inverse.Ordered.Axis
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 1900

private theorem two_columns {I R : Type} [Fintype I] [MeasurableSpace R]
    (μ : I → Measure R) [∀ i, IsProbabilityMeasure (μ i)]
    (i j : I) (ne : i ≠ j) (all : ∀ k, k = i ∨ k = j) :
    (Measure.pi μ).map (fun v => (v i,v j)) = (μ i).prod (μ j) := by
  have pair : (univ : Finset I) = {i,j} := by
    ext k
    simp [all k]
  symm
  apply Measure.prod_eq
  intro s t hs ht
  let r : I → Set R := fun k => if k = i then s else t
  have eq : (fun v : I → R => (v i,v j)) ⁻¹' (s ×ˢ t) = Set.univ.pi r := by
    ext v
    simp only [Set.mem_preimage,Set.mem_prod,Set.mem_pi,Set.mem_univ,true_implies]
    constructor
    · intro h k
      rcases all k with rfl|rfl
      · simpa [r] using h.1
      · simpa [r,ne.symm] using h.2
    · intro h
      exact ⟨by simpa [r] using h i,by simpa [r,ne.symm] using h j⟩
  rw [Measure.map_apply ((measurable_pi_apply i).prodMk (measurable_pi_apply j)) (hs.prod ht),
    eq,Measure.pi_pi,pair,Finset.prod_pair ne]
  simp [r,ne.symm]

variable {I : Type} {S : Scheme} {D : Layout S I}
    (a : Axis D) (B : Obj D)

theorem column_pair (sat : Rich D B) (closed : a.ClosedTests)
    (ok : ∀ i : D.support, Legal D ∅ i) (card : 3 ≤ Fintype.card D.support)
    {R : Type} [MeasurableSpace R] [StandardBorelSpace R]
    {C : (B.val.base.L 1).X → R} (mC : Measurable[(B.val.base.L 1).H] C)
    (s i j : D.support) (ne : i ≠ j) :
    ∀ᵐ x ∂(B.val.base.L 2).μ,
      (condExpKernel (B.val.base.L 2).μ (commonLabel B 0 ⊔ a.slice B 1 s) x).map
          (fun y => (C (diagColumn B i y),C (diagColumn B j y))) =
        ((condExpKernel (B.val.base.L 1).μ (a.localInfo B 0 s) (diagColumn B i x)).map C).prod
        ((condExpKernel (B.val.base.L 1).μ (a.localInfo B 0 s) (diagColumn B j x)).map C) := by
  let J : Finset I := {i.val,j.val}
  have sub : J ⊂ D.support := by
    refine ⟨insert_subset i.property (singleton_subset_iff.mpr j.property),?_⟩
    intro bad
    have le := card_le_card bad
    have bound : J.card ≤ 2 := (card_insert_le _ _).trans (by simp)
    rw [Fintype.card_coe] at card
    omega
  let l : J := ⟨i.val,by simp [J]⟩
  let r : J := ⟨j.val,by simp [J]⟩
  have lr : l ≠ r := fun h => ne (Subtype.ext (congrArg (fun k : J => k.val) h))
  have all (k : J) : k = l ∨ k = r := by
    have h : k.val = i.val ∨ k.val = j.val := by simpa only [J,mem_insert,mem_singleton] using k.property
    exact h.imp Subtype.ext Subtype.ext
  have mc := mC.mono (B.val.base.L 1).sub le_rfl
  have mf : Measurable (fun z (k : J) => C (B.val.base.face (D.last 1 k) z)) :=
    measurable_pi_lambda _ fun k => mc.comp (B.val.base.preserve (D.last 1 k)).measurable
  filter_upwards [(a.column_law B 0 s J sat closed (ok s) sub true C mC).2] with x hx
  let μ (k : J) := (condExpKernel (B.val.base.L 1).μ (a.localInfo B 0 s)
    (B.val.base.face (D.last 1 k) x)).map C
  haveI : ∀ k, IsProbabilityMeasure (μ k) := fun k => isProbabilityMeasure_map mc.aemeasurable
  have eq := two_columns μ l r lr all
  change _ = Measure.pi μ at hx
  rw [← hx,Measure.map_map ((measurable_pi_apply l).prodMk (measurable_pi_apply r)) mf] at eq
  exact eq

end Dynamics.JointRotation.Join.Saturation.Inverse.Ordered.Axis
