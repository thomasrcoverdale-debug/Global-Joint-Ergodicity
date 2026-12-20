import Dynamics.SevenGridMarginal
import Dynamics.SevenGridBase
import Dynamics.SevenGridCells
import Dynamics.SevenGridLaw
import Dynamics.SevenLiftTripleMP
import Dynamics.SevenLiftColumn

/-! # The parameter identity for two columns of a retained square

First condition on both globals. Redraw the two column codes after
conditioning further on the full intersecting row. Their conditional
cells use the same column global and the two actual lower-slot codes.
-/
open MeasureTheory ProbabilityTheory Filter
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Saturation.Inverse.Ordered.Axis
open Profiles Dynamics.Joint.Strip.Labels
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 1800
variable {I : Type} {S : Scheme} {D : Layout S I}
    (a : Axis D) (B : Obj D) {u : (B.val.base.L 0).X → ℕ → Bool}
    [Nonempty (B.val.base.L 1).X]
    {R : Type} [MeasurableSpace R] [StandardBorelSpace R] {C : (B.val.base.L 1).X → R}

omit [Nonempty (B.val.base.L 1).X] in
theorem grid_lower_meas (hu : FactorCode (B.val.base.L 0).μ (B.val.base.L 0).H u)
    (i : D.support) : Measurable (lower B i u) :=
  (hu.measurable.mono hu.le le_rfl).comp (B.val.base.preserve (D.last 0 i)).measurable

omit [Nonempty (B.val.base.L 1).X] in
theorem grid_meet (i j : D.support) (w : (B.val.base.L 2).X) :
    lower B j u (a.row B 1 i w) = lower B i u (diagColumn B j w) :=
  congrArg u ((a.meet_row B i j w).symm.trans (a.meet_col B i j w))

theorem local_on_global (hu : FactorCode (B.val.base.L 0).μ (B.val.base.L 0).H u)
    (s : D.support) :
    ∀ᵐ z ∂(B.val.base.L 1).μ, let π := condExpKernel (B.val.base.L 1).μ (B.val.label 1) z
      ∀ᵐ y ∂π, condExpKernel (B.val.base.L 1).μ (a.localInfo B 0 s) y =
        cells π (lower B s u) (lower B s u y) := by
  obtain ⟨b,hb⟩ := exists_factorCode (B.val.base.L 1).μ (B.val.sub 1)
  have hs : FactorCode (B.val.base.L 1).μ
      ((B.val.base.L 0).H.comap (a.row B 0 s)) (lower B s u) := by
    unfold row
    rw [a.firstZero]
    exact hu.pull_code (B.val.base.preserve (D.last 0 s))
  exact Grid.inside_cells hb hs

variable (r : D.support) (sat : Rich D B) (closed : a.ClosedTests)
    (ok : ∀ i : D.support, Legal D ∅ i) (card : 3 ≤ Fintype.card D.support)
    (sameR : ∀ i j : D.support, D.sameLabel (a.first 1 i) (a.first 1 j))
    (sameC : ∀ i j : D.support, D.sameLabel (D.last 1 i) (D.last 1 j))
    (hu : FactorCode (B.val.base.L 0).μ (B.val.base.L 0).H u)
    (mC : Measurable[(B.val.base.L 1).H] C)

abbrev gridPost (w : (B.val.base.L 2).X) :=
  condExpKernel (B.val.base.L 2).μ (a.globals B r) w
abbrev gridFaceLaw (z : (B.val.base.L 1).X) :=
  condExpKernel (B.val.base.L 1).μ (B.val.label 1) z

include sat closed ok card sameR sameC in
theorem grid_triple (s i j : D.support) (ne : i ≠ j) :
    ∀ᵐ w ∂(B.val.base.L 2).μ,
      (a.gridPost B r w).map
        (fun x => (a.row B 1 s x,C (diagColumn B i x),C (diagColumn B j x))) =
        gridFaceLaw B (a.row B 1 r w) ⊗ₘ
          Counted.columns (gridFaceLaw B (diagColumn B r w)) (lower B s u)
            (grid_lower_meas B hu i) (grid_lower_meas B hu j) (mC.mono (B.val.base.L 1).sub le_rfl) := by
  have le : a.globals B r ≤ commonLabel B 0 ⊔ a.slice B 1 s := by
    unfold globals
    rw [← a.rowGlobal_eq B s r (sameR s r)]
    exact sup_le_sup le_rfl (MeasurableSpace.comap_mono (B.val.sub 1))
  have sub : commonLabel B 0 ⊔ a.slice B 1 s ≤ (B.val.base.L 2).m :=
    sup_le (Field.sub B.val (D.earlier 1))
      (B.val.base.preserve (a.first 1 s)).measurable.comap_le
  have mr : Measurable[commonLabel B 0 ⊔ a.slice B 1 s] (a.row B 1 s) :=
    (comap_measurable (a.row B 1 s)).mono le_sup_right le_rfl
  have pair := a.column_pair B sat closed ok card mC s i j ne
  have hh := keep_code sub mr (ae_of_all (B.val.base.L 2).μ fun _ => trivial)
  have lc := (B.val.base.preserve (D.last 1 r)).quasiMeasurePreserving.ae
    (a.local_on_global B hu s)
  filter_upwards [disintegrate_below (B.val.base.L 2).μ le sub,
    ae_inside (a.globals_le B r) hh,ae_inside (a.globals_le B r) pair,lc,
    a.row_marginal B r s sat closed (ok s) (sameR s r),
    a.col_marginal B r i sat closed (ok r) (sameC i r),
    a.col_marginal B r j sat closed (ok r) (sameC j r)] with w mix hw hpair local' row' ci cj
  have mc := mC.mono (B.val.base.L 1).sub le_rfl
  refine map_triple_mp mix _ row' _ ((mc.comp ci.measurable).prodMk (mc.comp cj.measurable)) _
    ?_ (hw.mono fun _ h => h.mono fun _ h' => h'.1)
  filter_upwards [hpair,ci.quasiMeasurePreserving.ae local',cj.quasiMeasurePreserving.ae local']
    with x hx hxi hxj
  rw [Counted.columns_apply,a.grid_meet B s i,a.grid_meet B s j]
  exact hx.trans (congrArg₂ Measure.prod (congrArg (Measure.map C) hxi) (congrArg (Measure.map C) hxj))


include sat closed ok card sameR sameC in
theorem grid_law :
    ∀ᵐ w ∂(B.val.base.L 2).μ,
      GridLaw (joint B 0) (grid_lower_meas B hu) (mC.mono (B.val.base.L 1).sub le_rfl)
        (fun j => a.row B 1 j) (fun j => diagColumn B j)
        (gridFaceLaw B (a.row B 1 r w)) (gridFaceLaw B (diagColumn B r w)) := by
  have all (s i j : D.support) :
      ∀ᵐ w ∂(B.val.base.L 2).μ, i ≠ j →
        (a.gridPost B r w).map
          (fun x => (a.row B 1 s x,C (diagColumn B i x),C (diagColumn B j x))) =
          gridFaceLaw B (a.row B 1 r w) ⊗ₘ
            Counted.columns (gridFaceLaw B (diagColumn B r w)) (lower B s u)
              (grid_lower_meas B hu i) (grid_lower_meas B hu j) (mC.mono (B.val.base.L 1).sub le_rfl) := by
    by_cases ne : i ≠ j
    · exact (a.grid_triple B r sat closed ok card sameR sameC hu mC s i j ne).mono fun _ h _ => h
    · exact ae_of_all _ fun _ h => (ne h).elim
  filter_upwards [ae_all_iff.mpr fun i => a.row_marginal B r i sat closed (ok i) (sameR i r),
    ae_all_iff.mpr fun j => a.col_marginal B r j sat closed (ok r) (sameC j r),
    ae_inside (a.globals_le B r) (a.exact_grid B sat.sat closed ok card),
    ae_all_iff.mpr fun s => ae_all_iff.mpr fun i => ae_all_iff.mpr (all s i)]
    with w rows cols grid triple
  exact ⟨inferInstance,a.gridPost B r w,rows,cols,
    grid.mono fun x hx => ⟨fun i j => a.grid_meet B i j x,hx⟩,triple⟩

end Dynamics.JointRotation.Join.Saturation.Inverse.Ordered.Axis
