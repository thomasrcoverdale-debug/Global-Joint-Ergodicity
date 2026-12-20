import Dynamics.FifthSquareBlock

/-!
# Reading one group of columns after another

Starting from the product law on single planes, refine it by reading the
entire previously exposed columns. The next column still sees only its
own parameter. Exposing a whole group one column at a time gives the
conditional law required for the operator square.
-/
open MeasureTheory Filter
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Saturation.Inverse.Ordered
open Dynamics.JointRotation.Plane.Shared
set_option maxHeartbeats 300000

section Columns
variable {Ω I : Type} {P : MeasurableSpace Ω} {C Q : I → MeasurableSpace Ω}
    [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {J A R : Finset I}

/-- Condition on any subcollection U of the other columns, within the
same proper family J. -/
theorem column_after
    (law : ProductLaw μ P (fun i : J => C i) (fun i : J => Q i))
    (hp : P ≤ m) (hc : ∀ j, C j ≤ m) (hq : ∀ j, Q j ≤ C j) (hQ : ∀ j, Q j ≤ P)
    {U : Finset I} (u : U ⊆ J) {j : I} (hj : j ∈ J) (hu : j ∉ U) :
    Stable μ (C j) (P ⊔ block C U) (Q j) := by
  let E := fun i : J => if i.val ∈ U then C i else Q i
  have eQ (i : J) : Q i ≤ E i := by
    unfold E
    split
    · exact hq _
    · exact le_rfl
  have eC (i : J) : E i ≤ C i := by
    unfold E
    split
    · exact le_rfl
    · exact hq _
  have em (i : J) : E i ≤ m := (eC i).trans (hc _)
  have reg := plane_stable (law.refine_planes hp (fun _ => hc _) eQ eC)
    em (⟨j,hj⟩ : J)
  have sub : block C U ≤ ⨆ i, E i := by
    refine iSup_le fun i => le_iSup_of_le (⟨i,u i.property⟩ : J) ?_
    simp [E,i.property]
  have e : E ⟨j,hj⟩ = Q j := if_neg hu
  rw [e] at reg
  exact reg.trim (sup_le hp (iSup_le em)) (sup_le_sup le_rfl sub)
    ((hQ _).trans le_sup_left) le_rfl

/-- Conditional law of A given the parent field and R, with each column
of A conditioned only on its own retained entries. -/
theorem column_block
    (law : ProductLaw μ P (fun i : (A ∪ R : Finset I) => C i) (fun i : (A ∪ R : Finset I) => Q i))
    (hp : P ≤ m) (hc : ∀ j, C j ≤ m) (hq : ∀ j, Q j ≤ C j) (hQ : ∀ j, Q j ≤ P)
    (disj : Disjoint A R) :
    Stable μ (block C A) (P ⊔ block C R) (block Q A) := by
  have hs : block Q A ≤ P := iSup_le fun i => hQ i
  apply reveal_rows (O := P ⊔ block C R) (T := Q) (C := C) (sup_le hp (iSup_le fun i : R => hc i))
    (hs.trans le_sup_left) hc (fun i hi => le_iSup (fun j : A => Q j) ⟨i,hi⟩)
  intro U hU i hi hu
  rw [sup_assoc,← block_union]
  apply column_after (J := A ∪ R) law hp hc hq hQ _ (Finset.mem_union_left _ hi)
  · exact fun h => (Finset.mem_union.mp h).elim (Finset.disjoint_left.mp disj hi) hu
  · intro j hj
    exact (Finset.mem_union.mp hj).elim (Finset.mem_union_right _)
      (fun h => Finset.mem_union_left _ (hU h))

end Columns

namespace Axis
variable {I : Type} {S : Scheme} {D : Layout S I}
  (a : Axis D) (X : Obj D) (n : ℕ) (P A R : Finset I)

/-- A proper parent group has the upper product, even if a retained
row is not explicitly designated. -/
theorem upper_proper (sat : Saturated D X)
    (closed : a.ClosedTests) (proper : P ⊂ D.support) : a.Upper X P := by
  induction P using Finset.induction_on with
  | empty => exact a.upper_empty X
  | @insert b P hb _ =>
    exact a.upper_insert X P b sat (a.admissible X P b sat closed ⟨hb,proper⟩)

/-- One full column. -/
def column (j : I) : MeasurableSpace (X.val.base.L (n+2)).X :=
  (X.val.base.L (n+1)).m.comap (X.val.base.face (D.last (n+1) j))

/-- Its intersection with P and its own parameter. -/
def columnBase (j : I) : MeasurableSpace (X.val.base.L (n+2)).X :=
  (a.enlarged X P n).comap (X.val.base.face (D.last (n+1) j))

/-- Property 2 in regression form, for arbitrary disjoint column
groups A and R forming a proper subfamily. -/
theorem grouped_columns (sat : Saturated D X) (closed : a.ClosedTests)
    (proper : P ⊂ D.support) (disj : Disjoint A R) (hcols : A ∪ R ⊂ D.support) :
    Stable (X.val.base.L (n+2)).μ (block (column X n) A)
      (a.exterior X n P R) (block (a.columnBase X n P) A) := by
  have law := a.upper_proper X P sat closed proper n (A ∪ R) hcols
  refine column_block (C := column X n) (Q := a.columnBase X n P)
    (P := a.enlarged X P (n+1)) law (a.enlarged_le X P _) (fun _ => ?_)
    (fun _ => ?_) (fun j => ?_) disj
  · exact (X.val.base.preserve _).measurable.comap_le
  · exact MeasurableSpace.comap_mono (a.enlarged_le X P n)
  · have h := a.param_map X P (D.last n j)
    rw [a.liftLast] at h
    exact h

/-- Property 2 disintegrated over the full parameter q. -/
theorem columns_on_cells (sat : Saturated D X) (closed : a.ClosedTests)
    (proper : P ⊂ D.support) (disj : Disjoint A R) (hcols : A ∪ R ⊂ D.support)
    {B U V W : Type} [MeasurableSpace B] [MeasurableSpace U] [MeasurableSpace V]
    [MeasurableSpace W] [StandardBorelSpace U] [Nonempty U] [StandardBorelSpace V]
    {q : (X.val.base.L (n+2)).X → B} {x : (X.val.base.L (n+2)).X → U}
    {y : (X.val.base.L (n+2)).X → V} {e : V → W}
    [Nonempty (X.val.base.L (n+2)).X]
    (hq : Measurable q) (hx : Measurable x) (hy : Measurable y) (he : Measurable e)
    (target : obs x ≤ block (column X n) A)
    (seen : obs q ⊔ obs y ≤ a.exterior X n P R)
    (small : block (a.columnBase X n P) A ≤ obs q ⊔ obs (e ∘ y)) :
    ∀ᵐ b ∂(X.val.base.L (n+2)).μ.map q,
      Stable (cells (X.val.base.L (n+2)).μ q b) (obs x) (obs y) (obs (e ∘ y)) := by
  letI : StandardBorelSpace (X.val.base.L (n+2)).X := X.val.base.std _
  have step := a.grouped_columns X n P A R sat closed proper disj hcols
  have sub : obs (e ∘ y) ≤ obs y := (he.comp (Measurable.of_comap_le le_rfl)).comap_le
  have trimmed := step.trim (a.exterior_le X n P R) seen (sup_le_sup le_rfl sub) small
  exact Stable.on_cells hq hx hy he (fun s hs => trimmed s (target s hs))

end Axis
end Dynamics.JointRotation.Join.Saturation.Inverse.Ordered
