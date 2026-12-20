import Dynamics.FifthSquareGeometry

/-!
# Fixed operator square from index geometry

No conditional identities or distribution laws are inputs. The groups
may be arbitrary finite sets, provided every two in the same direction
are disjoint and proper together. The observations are named by the
information they generate on the original diagram.
-/
open MeasureTheory Filter
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Saturation.Inverse.Ordered.Axis
open Dynamics.JointRotation.Plane.Shared

set_option maxHeartbeats 650000
set_option synthInstance.maxSize 1024
variable {M : Type} {S : Scheme} {D : Layout S M} {a : Axis D} {X : Obj D} {n : ℕ}

/-- A three-group split with every pair proper. -/
structure Groups (s P A B : Finset M) : Prop where
  pa : Disjoint P A
  pb : Disjoint P B
  ab : Disjoint A B
  upa : P ∪ A ⊂ s
  upb : P ∪ B ⊂ s
  uab : A ∪ B ⊂ s
section Operators
variable {Q B I J C E U V Y Z T W : Type}
  [MeasurableSpace Q] [MeasurableSpace B] [MeasurableSpace I] [MeasurableSpace J]
  [MeasurableSpace C] [MeasurableSpace E] [MeasurableSpace U] [MeasurableSpace V]
  [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace T] [MeasurableSpace W]
  [StandardBorelSpace B] [StandardBorelSpace I] [StandardBorelSpace C] [StandardBorelSpace E]
  [StandardBorelSpace U] [StandardBorelSpace W] [Nonempty W]
  [StandardBorelSpace Y] [Nonempty Y] [StandardBorelSpace Z] [Nonempty Z]
  [StandardBorelSpace T] [Nonempty T] [Nonempty (X.val.base.L (n+2)).X]
  {q : (X.val.base.L (n+2)).X → Q} {p : (X.val.base.L (n+2)).X → B}
  {i : B → I} {j : B → J} {c : B → C} {d : B → E}
  {x : (X.val.base.L (n+2)).X → W} {y : (X.val.base.L (n+2)).X → Y}
  {z : (X.val.base.L (n+2)).X → Z} {t : (X.val.base.L (n+2)).X → T}
  {row : (X.val.base.L (n+2)).X → U} {r : U → V}

variable [StandardBorelSpace J] [StandardBorelSpace V]
    {P A A' R L N : Finset M}

/-- On almost every full-parameter fibre of the saturated diagram,
the named grouped entries have edge kernels with the rectangle,
commutation, projected span, intertwining and Gram identities. -/
theorem fixed_grouped_square
    (sat : Saturated D X) (closed : a.ClosedTests)
    (rows : Groups D.support P A A') (cols : Groups D.support R L N)
    (hq : Measurable q) (hp : Measurable p) (hi : Measurable i) (hj : Measurable j)
    (hc : Measurable c) (hd : Measurable d) (hx : Measurable x) (hy : Measurable y)
    (hz : Measurable z) (ht : Measurable t) (hm : Measurable row) (hr : Measurable r)
    (full : obs q = (X.val.base.L (n+2)).H)
    (outside : obs p ≤ a.exterior X n P R)
    (upper : obs row = block (a.slice X (n+1)) P)
    (er : obs (r ∘ row) = a.entry X n P R)
    (ei : obs (i ∘ p) = a.entry X n A R)
    (ej : obs (j ∘ p) = a.entry X n A' R)
    (ec : obs (c ∘ p) = a.entry X n P L)
    (ed : obs (d ∘ p) = a.entry X n P N)
    (ex : obs x = a.entry X n A L) (ey : obs y = a.entry X n A N)
    (ez : obs z = a.entry X n A' L) (et : obs t = a.entry X n A' N) :
    ∀ᵐ b ∂(X.val.base.L (n+2)).μ.map q,
      OperatorSquare (cells (X.val.base.L (n+2)).μ q b) p i j c d x y z t := by
  have hP : P ⊂ D.support :=
    lt_of_le_of_lt (α := Finset M) Finset.subset_union_left rows.upa
  have hR : R ∪ (∅ : Finset M) ⊂ D.support := by
    rw [Finset.union_empty]
    exact lt_of_le_of_lt (α := Finset M) Finset.subset_union_left cols.upa
  have hcd : Measurable[obs row] (fun w => (c (p w),d (p w))) := by
    have hc' : Measurable[obs row] (c ∘ p) := Measurable.of_comap_le (by
      change obs (c ∘ p) ≤ obs row
      rw [ec,upper]
      exact a.entry_row X n _ _)
    have hd' : Measurable[obs row] (d ∘ p) := Measurable.of_comap_le (by
      change obs (d ∘ p) ≤ obs row
      rw [ed,upper]
      exact a.entry_row X n _ _)
    exact hc'.prodMk hd'
  have left : obs (fun w => (x w,z w)) ≤ block (column X n) L := by
    rw [obs_pair,ex,ez]
    exact sup_le (a.entry_column X n _ _) (a.entry_column X n _ _)
  have right : obs (fun w => (y w,t w)) ≤ block (column X n) N := by
    rw [obs_pair,ey,et]
    exact sup_le (a.entry_column X n _ _) (a.entry_column X n _ _)
  have fixed := saturated_operator_square (a := a) (X := X) (n := n) sat closed
    hq hp hi hj hc hd hx hy hz ht hm hr hcd
    (by
      rw [full,ei,upper,er]
      exact a.read_col X n hP (by simp) hR (a.entry_column X n A R)
        (le_sup_right.trans le_sup_left))
    (by
      rw [full,ec]
      exact a.read_col X n hP cols.pa.symm (by rw [Finset.union_comm]; exact cols.upa) left outside)
    (by
      rw [full,ed]
      exact a.read_col X n hP cols.pb.symm (by rw [Finset.union_comm]; exact cols.upb) right outside)
    (by
      rw [full,ey,ei,ex]
      exact a.read_row X n L N rows.upa rows.pa.symm outside left)
    (by
      rw [full,et,ej,ez]
      exact a.read_row X n L N rows.upb rows.pb.symm outside left)
    (by
      rw [full,ex,ei,ey]
      exact a.read_row X n N L rows.upa rows.pa.symm outside right)
    (by
      rw [full,ez,ej,et]
      exact a.read_row X n N L rows.upb rows.pb.symm outside right)
  have ix : a.Separated X n (obs (i ∘ p)) (obs x) := by
    rw [ei,ex]; exact a.separated_col X n A cols.pa cols.upa
  have iy : a.Separated X n (obs (i ∘ p)) (obs y) := by
    rw [ei,ey]; exact a.separated_col X n A cols.pb cols.upb
  have jz : a.Separated X n (obs (j ∘ p)) (obs z) := by
    rw [ej,ez]; exact a.separated_col X n A' cols.pa cols.upa
  have jt : a.Separated X n (obs (j ∘ p)) (obs t) := by
    rw [ej,et]; exact a.separated_col X n A' cols.pb cols.upb
  have cx : a.Separated X n (obs (c ∘ p)) (obs x) := by
    rw [ec,ex]; exact a.separated_row X n L rows.pa rows.upa
  have cz : a.Separated X n (obs (c ∘ p)) (obs z) := by
    rw [ec,ez]; exact a.separated_row X n L rows.pb rows.upb
  have dy : a.Separated X n (obs (d ∘ p)) (obs y) := by
    rw [ed,ey]; exact a.separated_row X n N rows.pa rows.upa
  have dt : a.Separated X n (obs (d ∘ p)) (obs t) := by
    rw [ed,et]; exact a.separated_row X n N rows.pb rows.upb
  have ri : a.Separated X n (obs (r ∘ row)) (obs (i ∘ p)) := by
    rw [er,ei]; exact a.separated_row X n R rows.pa rows.upa
  have cd : a.Separated X n (obs (c ∘ p)) (obs (d ∘ p)) := by
    rw [ec,ed]; exact a.separated_col X n P cols.ab cols.uab
  filter_upwards [fixed,
    ix.pair sat closed hq full (hi.comp hp) hx,iy.pair sat closed hq full (hi.comp hp) hy,
    jz.pair sat closed hq full (hj.comp hp) hz,jt.pair sat closed hq full (hj.comp hp) ht,
    cx.pair sat closed hq full (hc.comp hp) hx,cz.pair sat closed hq full (hc.comp hp) hz,
    dy.pair sat closed hq full (hd.comp hp) hy,dt.pair sat closed hq full (hd.comp hp) ht,
    ri.pair sat closed hq full (hr.comp hm) (hi.comp hp),
    cd.pair sat closed hq full (hc.comp hp) (hd.comp hp)]
    with b h h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  exact h ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩

end Operators
end Dynamics.JointRotation.Join.Saturation.Inverse.Ordered.Axis
