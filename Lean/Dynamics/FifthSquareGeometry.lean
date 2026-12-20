import Dynamics.FifthSquarePairs

/-!
# Actual grouped cells and the square fields

Read a cell by the first-row map followed by the last-column map.
The commuting face identity makes this the same cell when read in
the reverse order. All comparisons are now derived from membership in
the finite sets of rows and columns.
-/
open MeasureTheory Filter
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Saturation.Inverse.Ordered.Axis
open Dynamics.JointRotation.Plane.Shared
set_option maxHeartbeats 350000

variable {M : Type} {S : Scheme} {D : Layout S M} (a : Axis D) (X : Obj D) (n : ℕ)

/-- Field of the grouped entry at row set A and column set R. -/
def entry (A R : Finset M) : MeasurableSpace (X.val.base.L (n+2)).X :=
  ⨆ i : A, ⨆ j : R, ((X.val.base.L n).m.comap (X.val.base.face (D.last n j))).comap
    (a.row X (n+1) i)

theorem entry_row (A R : Finset M) :
    a.entry X n A R ≤ block (a.slice X (n+1)) A := by
  exact iSup_mono fun _ => iSup_le fun _ =>
    MeasurableSpace.comap_mono (X.val.base.preserve _).measurable.comap_le

theorem entry_column (A R : Finset M) :
    a.entry X n A R ≤ block (column X n) R := by
  unfold entry
  refine iSup_le fun i => iSup_mono fun j => ?_
  rw [MeasurableSpace.comap_comp, a.commute_row X i (D.last n j),
    ← MeasurableSpace.comap_comp,a.liftLast]
  exact MeasurableSpace.comap_mono (X.val.base.preserve _).measurable.comap_le

theorem entry_union (A R J : Finset M) :
    a.entry X n A (R ∪ J) ≤ a.entry X n A R ⊔ a.entry X n A J := by
  unfold entry
  apply iSup_le
  intro i
  apply iSup_le
  rintro ⟨j,hj⟩
  rcases Finset.mem_union.mp hj with h|h
  · apply le_sup_of_le_left
    exact le_iSup_of_le i (le_iSup_of_le (⟨j,h⟩ : R) le_rfl)
  · apply le_sup_of_le_right
    exact le_iSup_of_le i (le_iSup_of_le (⟨j,h⟩ : J) le_rfl)

theorem interior_entry (A R : Finset M) :
    a.interior X n A R ≤ (X.val.base.L (n+2)).H ⊔ a.entry X n A R := by
  refine sup_le le_sup_left (iSup_le fun j => ?_)
  unfold retained Layout.partialJoint
  simp only [Field.read,MeasurableSpace.comap_sup,MeasurableSpace.comap_iSup]
  exact sup_le_sup (X.property.restrictParam (a.first (n+1) j))
    (le_iSup_of_le j le_rfl)

theorem base_entry (P R : Finset M) :
    block (a.columnBase X n P) R ≤ (X.val.base.L (n+2)).H ⊔ a.entry X n P R := by
  refine iSup_le fun j => ?_
  unfold columnBase enlarged
  rw [MeasurableSpace.comap_sup, MeasurableSpace.comap_iSup]
  refine sup_le_sup (X.property.restrictParam (D.last (n+1) j)) (iSup_le fun i => ?_)
  unfold entry slice
  apply le_iSup_of_le i
  apply le_iSup_of_le j
  rw [MeasurableSpace.comap_comp, MeasurableSpace.comap_comp,
    a.commute_row X i (D.last n j),a.liftLast]

theorem separated_row {A B : Finset M} (R : Finset M)
    (hd : Disjoint A B) (hp : A ∪ B ⊂ D.support) :
    a.Separated X n (a.entry X n A R) (a.entry X n B R) :=
  ⟨A,B,hd,hp,Or.inl ⟨a.entry_row X n _ _,a.entry_row X n _ _⟩⟩

theorem separated_col (A : Finset M) {R J : Finset M}
    (hd : Disjoint R J) (hp : R ∪ J ⊂ D.support) :
    a.Separated X n (a.entry X n A R) (a.entry X n A J) :=
  ⟨R,J,hd,hp,Or.inr ⟨a.entry_column X n _ _,a.entry_column X n _ _⟩⟩

/-- Reading a column after the entire upper row and first column. -/
theorem read_col {P R J : Finset M} {U V : MeasurableSpace (X.val.base.L (n+2)).X}
    (hp : P ⊂ D.support) (hd : Disjoint J R) (hJ : J ∪ R ⊂ D.support)
    (hu : U ≤ block (column X n) J) (hv : V ≤ a.exterior X n P R) :
    a.Reads X n (X.val.base.L (n+2)).H U V (a.entry X n P J) :=
  ⟨P,J,R,sup_le (le_sup_left.trans le_sup_left) hv,
    Or.inr ⟨hp,hd,hJ,hu,a.base_entry X n P J⟩⟩

/-- Reading an opposite entry given p and the visible two entries in
column group J. Parent group P and rows A are disjoint. -/
theorem read_row {P A R : Finset M} (J K : Finset M)
    {U V : MeasurableSpace (X.val.base.L (n+2)).X}
    (hp : P ∪ A ⊂ D.support) (hd : Disjoint A P)
    (hu : U ≤ a.exterior X n P R) (hv : V ≤ block (column X n) J) :
    a.Reads X n (X.val.base.L (n+2)).H (a.entry X n A K)
      (U ⊔ V) (a.entry X n A R ⊔ a.entry X n A J) := by
  refine ⟨P,A,R ∪ J,?_,Or.inl ⟨hd,hp,a.entry_row X n _ _,
    (a.interior_entry X n A _).trans (sup_le_sup le_rfl (a.entry_union X n A R J))⟩⟩
  have eq : a.exterior X n P (R ∪ J) = a.exterior X n P R ⊔ block (column X n) J := by
    change a.enlarged X P (n+1) ⊔ block (column X n) (R ∪ J) = _
    rw [block_union,← sup_assoc]
    rfl
  rw [eq]
  exact sup_le (le_sup_left.trans (le_sup_left.trans le_sup_left)) (sup_le_sup hu hv)

end Dynamics.JointRotation.Join.Saturation.Inverse.Ordered.Axis
