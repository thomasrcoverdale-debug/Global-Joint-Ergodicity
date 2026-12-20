import Dynamics.SixthPartnerAll
import Dynamics.SixthLocalEvent

/-! # Actual cell law of each sampled column code -/
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Saturation.Inverse.Ordered.Axis
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 2000

private theorem one_marginal {J Q : Type} [Fintype J] [MeasurableSpace Q]
    (ν : J → Measure Q) [∀ j, IsProbabilityMeasure (ν j)] (j : J) :
    (Measure.pi ν).map (fun y => y j) = ν j := by
  ext s hs
  rw [Measure.map_apply (measurable_pi_apply j) hs]
  change Measure.pi ν (Function.eval j ⁻¹' s) = _
  rw [← Set.univ_pi_update_univ,Measure.pi_pi,Finset.prod_eq_single j]
  · simp
  · intro k _ h
    simp [Function.update_of_ne h]
  · simp

variable {I : Type} {S : Scheme} {D : Layout S I}
  (a : Axis D) (B : Obj D)
  (sat : Rich D B) (closed : a.ClosedTests)
  (ok : ∀ j : D.support, Legal D ∅ j)
  {d : (B.val.base.L 1).X → ℕ → Bool}
  {ξ : Kernel (ℕ → Bool) (D.support → (B.val.base.L 0).X)}
  {η : D.support → Kernel (ℕ → Bool) (B.val.base.L 0).X}
  (hd : FactorCode (B.val.base.L 1).μ (B.val.base.L 1).H d)
  (hξ : ∀ᵐ w ∂(B.val.base.L 1).μ, ξ (d w) = joint B 0 w ∧
    ∀ j, η j (d w) = localCell B 0 j w)

include sat closed ok hd hξ in
theorem draw_cell {P : (ℕ → Bool) → Prop} (hp : ∀ᵐ q ∂(B.val.base.L 1).μ.map d, P q) :
    ∀ᵐ w ∂(B.val.base.L 2).μ, ∀ i j : D.support,
      ∀ᵐ q ∂a.draws B 0 i D.support d w j,
        η i q = η j (d (a.row B 1 i w)) ∧ P q := by
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
  let J : Finset I := {j.val}
  let l : J := ⟨j.val,mem_singleton_self _⟩
  have sub : J ⊂ D.support := by simpa [J] using (ok j).2
  have md := hd.measurable.mono hd.le le_rfl
  have hp' := ae_of_ae_map md.aemeasurable hp
  have rg := (B.val.base.preserve (a.first 1 i)).quasiMeasurePreserving.ae hξ
  have cg := (B.val.base.preserve (D.last 1 j)).quasiMeasurePreserving.ae (hξ.and hp')
  filter_upwards [a.column_samples B 0 i J d sat closed (ok i) sub hd.measurable
    (rg.and cg)] with w hw
  let k := a.draws B 0 i J d w
  haveI : ∀ b, IsProbabilityMeasure (k b) := fun _ =>
    isProbabilityMeasure_map md.aemeasurable
  change ∀ᵐ q ∂k l, _
  rw [← one_marginal k l]
  filter_upwards [Plane.ae_sections (measurable_pi_apply l) hw] with q hq
  obtain ⟨z,rfl,y,er,rfl,hr,hc,hy⟩ := hq
  have er' : d (a.row B 1 i y) = d (a.row B 1 i w) := er
  rw [← er']
  refine ⟨?_,hy⟩
  change η i (d (B.val.base.face (D.last 1 j) y)) = _
  rw [hc.2 i]
  refine Eq.trans ?_ (hr.2 j).symm
  exact congrArg (B.val.base.L 0).posterior
    ((a.meet_col B i j y).symm.trans (a.meet_row B i j y))

end Dynamics.JointRotation.Join.Saturation.Inverse.Ordered.Axis
