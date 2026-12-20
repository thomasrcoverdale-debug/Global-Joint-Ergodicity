import Dynamics.SixthUngroupGrid

/-! # Active support of simultaneous block factorizations -/
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Saturation.Inverse.Ordered.Axis
open Plane Plane.Shared
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 1400000

variable {I : Type} {S : Scheme} {D : Layout S I}
  (a : Axis D) (B : Obj D) (i j : D.support) (t : Others i) (l : Others j)
  {ρ σ : Measure (D.support → (B.val.base.L 0).X)}

theorem grid_corner_marginals (ν : Measure (B.val.base.L 2).X)
    (hp : MeasurePreserving (a.alongRow B 0 i) ν ρ)
    (hq : MeasurePreserving (alongCol B 0 j) ν σ) :
    MeasurePreserving (fun v => v j) ρ (ν.map (a.meet B 0 i j)) ∧
    MeasurePreserving (fun v => v i) σ (ν.map (a.meet B 0 i j)) := by
  refine ⟨⟨measurable_pi_apply _,?_⟩,⟨measurable_pi_apply _,?_⟩⟩
  · rw [← hp.map_eq,Measure.map_map (measurable_pi_apply _) hp.measurable]
    exact congrArg (fun f => ν.map f) (funext (a.meet_row B i j)).symm
  · rw [← hq.map_eq,Measure.map_map (measurable_pi_apply _) hq.measurable]
    exact congrArg (fun f => ν.map f) (funext (a.meet_col B i j)).symm

theorem grid_support (ν : Measure (B.val.base.L 2).X) [IsProbabilityMeasure ν]
    (hp : MeasurePreserving (a.alongRow B 0 i) ν ρ)
    (hq : MeasurePreserving (alongCol B 0 j) ν σ) :
    let m := ν.map (a.grid_corner B i j t l)
    ∀ v : Lp ℂ 2 m,
      v ∈ blockSplit ν (a.grid_corner B i j t l) (a.grid_i B i j t l) (a.grid_j B i j t l) →
      v ∈ blockSplit ν (a.grid_corner B i j t l) (a.grid_c B i j t l) (a.grid_d B i j t l) →
      v ∈ Set.range (fun u => slotActive ρ m j (slotActive σ m i u)) := by
  haveI : Nonempty (B.val.base.L 0).X := ⟨a.meet B 0 i j (ae_of_all ν fun _ => trivial).exists.choose⟩
  obtain ⟨hm,hn⟩ := a.grid_corner_marginals B i j ν hp hq
  intro m v hc hr
  have ei : a.grid_i B i j t l = fun y => (others i ∘ alongCol B 0 j) y t :=
    funext (a.meet_col B t.val j)
  have ec : a.grid_c B i j t l = fun y => (others j ∘ a.alongRow B 0 i) y l :=
    funext (a.meet_row B i l.val)
  rw [ei,grid_j,blockSplit_eq] at hc
  rw [ec,grid_d,blockSplit_eq] at hr
  exact splits_in_common_range hp hq (ae_of_all _ (a.meet_row B i j))
    (ae_of_all _ (a.meet_col B i j)) hm hn hr hc

theorem grid_marginal (sat : Saturated D B) (closed : a.ClosedTests)
    (ok : Legal D ∅ i) (card : 3 ≤ Fintype.card D.support) :
    ∀ᵐ w ∂(B.val.base.L 2).μ, ((B.val.base.L 2).posterior w).map (a.meet B 0 i j) =
      a.atCorner B i j w := by
  have good := joint_all B 0 (le_trans (by decide : 2 ≤ 3) card)
  have rowgood := (B.val.base.preserve (a.first 1 i)).quasiMeasurePreserving.ae good
  filter_upwards [a.row_joint B 0 i sat closed ok,rowgood] with w hp gr
  have mr : MeasurePreserving (fun y => y j) (a.atRow B i w) (a.atCorner B i j w) := by
    have eq : a.atCorner B i j w = localCell B 0 j (a.row B 1 i w) := by
      unfold atCorner
      rw [a.meet_row B i j w]
      rfl
    rw [eq]
    exact gr.1 j
  have eq : a.meet B 0 i j = (fun y => y j) ∘ a.alongRow B 0 i := funext (a.meet_row B i j)
  rw [eq]
  exact (mr.comp hp).map_eq

theorem grid_active (sat : Saturated D B) (closed : a.ClosedTests)
    (ok : Legal D ∅ i) (ok' : Legal D ∅ j) (card : 3 ≤ Fintype.card D.support) :
    ∀ᵐ w ∂(B.val.base.L 2).μ,
      let ν := (B.val.base.L 2).posterior w
      let m := a.atCorner B i j w
      ∀ v : Lp ℂ 2 m,
        v ∈ blockSplit ν (a.grid_corner B i j t l) (a.grid_i B i j t l) (a.grid_j B i j t l) →
        v ∈ blockSplit ν (a.grid_corner B i j t l) (a.grid_c B i j t l) (a.grid_d B i j t l) →
        v ∈ Set.range (fun u => slotActive (a.atRow B i w) m j (slotActive (atCol B j w) m i u)) := by
  filter_upwards [a.row_joint B 0 i sat closed ok,col_joint B 0 j ok',
    a.grid_marginal B i j sat closed ok card] with w hp hq em
  rw [← em]
  exact a.grid_support B i j t l _ hp hq

end Dynamics.JointRotation.Join.Saturation.Inverse.Ordered.Axis
