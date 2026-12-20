import Dynamics.FifthSquareCanonical
import Dynamics.SixthPolarOutside

/-! # The six outside pair laws and the conditional law over the corner
All observations are flexible up to the information they generate.
In particular singleton groups can be read without tuple wrappers. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Saturation.Inverse.Ordered.Axis
open Plane Plane.Shared
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 1536

variable {M : Type} {S : Scheme} {D : Layout S M} (a : Axis D) (X : Obj D) (n : ℕ)
   {I J C E Z : Type} [MeasurableSpace I] [MeasurableSpace J] [MeasurableSpace C]
   [MeasurableSpace E] [MeasurableSpace Z] [StandardBorelSpace I] [StandardBorelSpace J]
   [StandardBorelSpace C] [StandardBorelSpace E] [StandardBorelSpace Z]
   {i : (X.val.base.L (n+2)).X → I} {j : (X.val.base.L (n+2)).X → J}
   {c : (X.val.base.L (n+2)).X → C} {d : (X.val.base.L (n+2)).X → E}
   {z : (X.val.base.L (n+2)).X → Z} {P A B R L N : Finset M}

theorem outside_law (sat : Saturated D X) (closed : a.ClosedTests)
    (rows : Groups D.support P A B) (cols : Groups D.support R L N)
    (hi : Measurable i) (hj : Measurable j) (hc : Measurable c) (hd : Measurable d)
    (hz : Measurable z)
    (ei : obs i = a.entry X n A R) (ej : obs j = a.entry X n B R)
    (ec : obs c = a.entry X n P L) (ed : obs d = a.entry X n P N)
    (ez : obs z = a.entry X n P R) :
    ∀ᵐ w ∂(X.val.base.L (n+2)).μ,
      Cut.OutsideLaw (condExpKernel (X.val.base.L (n+2)).μ (X.val.base.L (n+2)).H w)
        i j c d z := by
  letI : Nonempty (X.val.base.L (n+2)).X :=
    ⟨(ae_of_all (X.val.base.L (n+2)).μ fun _ => trivial).exists.choose⟩
  letI : Nonempty (I × J) := Nonempty.map (fun w => (i w,j w)) inferInstance
  apply condition_field (μ := (X.val.base.L (n+2)).μ) (P := fun ρ => Cut.OutsideLaw ρ i j c d z) (X.val.base.L (n+2)).sub
  intro Q mQ q hq full
  have ij : a.Separated X n (obs i) (obs j) := by
    rw [ei,ej]; exact a.separated_row X n R rows.ab rows.uab
  have cd : a.Separated X n (obs c) (obs d) := by
    rw [ec,ed]; exact a.separated_col X n P cols.ab cols.uab
  have zi : a.Separated X n (obs z) (obs i) := by
    rw [ez,ei]; exact a.separated_row X n R rows.pa rows.upa
  have zj : a.Separated X n (obs z) (obs j) := by
    rw [ez,ej]; exact a.separated_row X n R rows.pb rows.upb
  have zc : a.Separated X n (obs z) (obs c) := by
    rw [ez,ec]; exact a.separated_col X n P cols.pa cols.upa
  have zd : a.Separated X n (obs z) (obs d) := by
    rw [ez,ed]; exact a.separated_col X n P cols.pb cols.upb
  have hP : P ⊂ D.support :=
    lt_of_le_of_lt (α := Finset M) Finset.subset_union_left rows.upa
  have hR : R ∪ (∅ : Finset M) ⊂ D.support := by
    rw [Finset.union_empty]
    exact lt_of_le_of_lt (α := Finset M) Finset.subset_union_left cols.upa
  let upper := fun w => (z w,c w,d w)
  have hr : a.Reads X n (obs q) (obs (fun w => (i w,j w))) (obs upper)
      (obs (Prod.fst ∘ upper)) := by
    change a.Reads _ _ _ _ _ (obs z)
    unfold upper
    simp only [obs_pair,full,ei,ej,ec,ed,ez]
    apply a.read_col X n hP (by simp) hR
    · exact sup_le (a.entry_column X n A R) (a.entry_column X n B R)
    · exact (sup_le (a.entry_row X n P R)
        (sup_le (a.entry_row X n P L) (a.entry_row X n P N))).trans
          (le_sup_right.trans le_sup_left)
  filter_upwards [ij.pair sat closed hq full hi hj,cd.pair sat closed hq full hc hd,
    zi.pair sat closed hq full hz hi,zj.pair sat closed hq full hz hj,
    zc.pair sat closed hq full hz hc,zd.pair sat closed hq full hz hd,
    hr.disintegrate sat closed hq (hi.prodMk hj) (hz.prodMk (hc.prodMk hd)) measurable_fst]
    with b h1 h2 h3 h4 h5 h6 h7
  exact ⟨h1,h2,h3,h4,h5,h6,h7⟩

end Dynamics.JointRotation.Join.Saturation.Inverse.Ordered.Axis
