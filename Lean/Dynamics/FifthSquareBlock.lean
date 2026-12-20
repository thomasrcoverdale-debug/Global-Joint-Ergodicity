import Dynamics.FifthSquareLaw
import Dynamics.FifthSaturationRoll

/-!
# Grouped regression by exposing entire rows

Saturating the countable list of *partial* outside fields lets us expose
an entire row at once. This bypasses the first exposure of all but one
column in the manuscript. The hidden group of columns need not have size
one. This proof works at any level where the shifted diagram is admissible.
-/
open MeasureTheory Filter
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Saturation.Inverse.Ordered
open Dynamics.JointRotation.Plane.Shared

set_option maxHeartbeats 300000

section Rows
variable {I Ω : Type} {O H : MeasurableSpace Ω} [m : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Joint information of the selected entries. -/
def block (C : I → MeasurableSpace Ω) (s : Finset I) : MeasurableSpace Ω :=
  ⨆ i : s, C i

omit m in
theorem block_insert (C : I → MeasurableSpace Ω) (s : Finset I) (i : I) :
    block C (Insert.insert i s) = block C s ⊔ C i := by
  unfold block
  apply le_antisymm
  · apply iSup_le
    rintro ⟨j,hj⟩
    rcases Finset.mem_insert.mp hj with rfl|h
    · exact le_sup_right
    · exact (le_iSup (fun k : s => C k) ⟨j,h⟩).trans le_sup_left
  · exact sup_le (iSup_le fun j => le_iSup (fun k : (Insert.insert i s : Finset I) =>
      C k) ⟨j,Finset.mem_insert_of_mem j.property⟩)
      (le_iSup (fun k : (Insert.insert i s : Finset I) => C k) ⟨i,Finset.mem_insert_self _ _⟩)

omit m in
theorem block_union (C : I → MeasurableSpace Ω) (s t : Finset I) :
    block C (s ∪ t) = block C s ⊔ block C t := by
  unfold block
  apply le_antisymm
  · apply iSup_le
    rintro ⟨j,hj⟩
    rcases Finset.mem_union.mp hj with hs|ht
    · exact (le_iSup (fun k : s => C k) ⟨j,hs⟩).trans le_sup_left
    · exact (le_iSup (fun k : t => C k) ⟨j,ht⟩).trans le_sup_right
  · exact sup_le (iSup_le fun j => le_iSup (fun k : (s ∪ t : Finset I) =>
      C k) ⟨j,Finset.mem_union_left _ j.property⟩)
      (iSup_le fun j => le_iSup (fun k : (s ∪ t : Finset I) =>
      C k) ⟨j,Finset.mem_union_right _ j.property⟩)

/-- Expose whole rows successively. Each projection may use an individual
smaller field T i, provided it lies inside the retained block H. -/
theorem reveal_rows {C T : I → MeasurableSpace Ω} {A : Finset I}
    (ho : O ≤ m) (hh : H ≤ O) (hc : ∀ i, C i ≤ m) (ht : ∀ i ∈ A, T i ≤ H)
    (step : ∀ R ⊆ A, ∀ i ∈ A, i ∉ R → Stable μ (C i) (O ⊔ block C R) (T i)) :
    Stable μ (block C A) O H := by
  induction A using Finset.induction_on with
  | empty =>
    have sub : block C ∅ ≤ H := iSup_le fun j => False.elim (Finset.not_mem_empty _ j.property)
    intro s hs
    have hm : StronglyMeasurable[H] (s.indicator (fun _ => (1:ℝ))) :=
      stronglyMeasurable_const.indicator (sub s hs)
    have hi : Integrable (s.indicator (fun _ => (1:ℝ))) μ :=
      (integrable_const _).indicator ((hh.trans ho) s (sub s hs))
    rw [condExp_of_stronglyMeasurable ho (hm.mono hh) hi,
      condExp_of_stronglyMeasurable (hh.trans ho) hm hi]
  | @insert i A hi ih =>
    have incl : A ⊆ Insert.insert i A := Finset.subset_insert i A
    have prev := ih (fun j hj => ht j (incl hj))
      (fun R hR j hj => step R (hR.trans incl) j (incl hj))
    have now := step A incl i (Finset.mem_insert_self _ _) hi
    have cb : block C A ≤ m := iSup_le fun j => hc j
    have res := prev.reveal ho cb (hc i) hh
      ((ht i (Finset.mem_insert_self _ _)).trans le_sup_left) now
    rw [block_insert]
    have sub : block C A ⊔ C i ≤ H ⊔ block C A ⊔ C i := sup_le_sup le_sup_right le_rfl
    exact fun s hs => res s (sub s hs)

end Rows

namespace Axis
variable {I : Type} {S : Scheme} {D : Layout S I}
  (a : Axis D) (X : Obj D) (n : ℕ) (P A J : Finset I)

/-- Global parameter, all parents, and all planes in J. -/
def exterior : MeasurableSpace (X.val.base.L (n+2)).X :=
  a.enlarged X P (n+1) ⊔ ⨆ j : J,
    (X.val.base.L (n+1)).m.comap (X.val.base.face (D.last (n+1) j))

/-- The old parameter and J-coordinates of just the retained row. -/
def retained (j : I) : MeasurableSpace (X.val.base.L (n+2)).X :=
  ((D.partialJoint n J).read X.val).comap (a.row X (n+1) j)

/-- Global parameter and J-coordinates in rows A. -/
def interior : MeasurableSpace (X.val.base.L (n+2)).X :=
  (X.val.base.L (n+2)).H ⊔ block (a.retained X n J) A

theorem exterior_le : a.exterior X n P J ≤ (X.val.base.L (n+2)).m :=
  sup_le (a.enlarged_le X P (n+1)) (iSup_le fun _ => (X.val.base.preserve _).measurable.comap_le)

theorem retained_le (j : I) : a.retained X n J j ≤ a.exterior X n P J := by
  unfold retained exterior Layout.partialJoint
  simp only [Field.read,MeasurableSpace.comap_sup,MeasurableSpace.comap_iSup]
  refine sup_le_sup ((X.property.restrictParam (a.first (n+1) j)).trans le_sup_left)
    (iSup_mono fun k => ?_)
  rw [MeasurableSpace.comap_comp, a.commute_row X j (D.last n k),
    ← MeasurableSpace.comap_comp,a.liftLast]
  exact MeasurableSpace.comap_mono (X.val.base.preserve _).measurable.comap_le

theorem interior_le : a.interior X n A J ≤ a.exterior X n P J :=
  sup_le (le_sup_left.trans le_sup_left) (iSup_le fun j => a.retained_le X n P J j)

theorem exterior_union (R : Finset I) :
    a.exterior X n (P ∪ R) J = a.exterior X n P J ⊔ block (a.slice X (n+1)) R := by
  unfold exterior enlarged
  change ((X.val.base.L (n+2)).H ⊔ block (a.slice X (n+1)) (P ∪ R)) ⊔ _ = _
  rw [block_union,← sup_assoc,sup_right_comm]
  rfl

/-- For each next exposed row, the old and enlarged partial joints are
literally the retained and exterior fields on the square. -/
theorem row_step (sat : Saturated D X) (j : I) (adm : Admissible D (a.rolled X P j)) :
    Stable (X.val.base.L (n+2)).μ (a.slice X (n+1) j)
      (a.exterior X n P J) (a.retained X n J j) := by
  have h := sat.stable (Y := ⟨_,adm⟩) (a.retain X P j) (partialJoint_mem D n J)
    (MeasurePreserving.id (X.val.base.L (n+2)).μ)
  simp only [Function.comp_id,MeasurableSpace.comap_id] at h
  change Stable (X.val.base.L (n+2)).μ (a.slice X (n+1) j)
    (a.enlarged X P (n+1) ⊔ ⨆ k : J, (X.val.base.L (n+1)).m.comap
      (X.val.base.face (a.lift (D.last n k)))) (a.retained X n J j) at h
  simp only [a.liftLast] at h
  exact h

/-- Property 3 on a saturated ordered diagram. Prior rows, the retained
subset and all extra outside entries are accounted for as actual fields. -/
theorem grouped_regression (sat : Saturated D X)
    (closed : a.ClosedTests) (disj : Disjoint A P) (proper : P ∪ A ⊂ D.support) :
    Stable (X.val.base.L (n+2)).μ (block (a.slice X (n+1)) A)
      (a.exterior X n P J) (a.interior X n A J) := by
  apply reveal_rows (C := a.slice X (n+1)) (T := a.retained X n J) (a.exterior_le X n P J)
    (a.interior_le X n P A J) (fun i => (X.val.base.preserve _).measurable.comap_le)
  · exact fun i hi => (le_iSup (fun k : A => a.retained X n J k) ⟨i,hi⟩).trans le_sup_right
  intro R hR i hi hx
  rw [← a.exterior_union X n P J R]
  apply a.row_step X n (P ∪ R) J sat i
  apply a.admissible X (P ∪ R) i sat closed
  refine ⟨fun h => (Finset.mem_union.mp h).elim (Finset.disjoint_left.mp disj hi) hx,?_⟩
  apply lt_of_le_of_lt (α := Finset I) _ proper
  intro j h
  rcases Finset.mem_insert.mp h with rfl|h
  · exact Finset.mem_union_right _ hi
  · exact Finset.union_subset_union (Finset.Subset.refl _) hR h

/-- Property 3 after conditioning on the full parameter q. The maps x,
y and e represent the target, the observed groups and projection to the
intersection with the target row. Only inclusions of information are
needed to identify the groups. -/
theorem grouped_on_cells (sat : Saturated D X)
    (closed : a.ClosedTests) (disj : Disjoint A P) (proper : P ∪ A ⊂ D.support)
    {B U V W : Type} [MeasurableSpace B] [MeasurableSpace U] [MeasurableSpace V]
    [MeasurableSpace W] [StandardBorelSpace U] [Nonempty U] [StandardBorelSpace V]
    {q : (X.val.base.L (n+2)).X → B} {x : (X.val.base.L (n+2)).X → U}
    {y : (X.val.base.L (n+2)).X → V} {e : V → W}
    [Nonempty (X.val.base.L (n+2)).X]
    (hq : Measurable q) (hx : Measurable x) (hy : Measurable y) (he : Measurable e)
    (target : obs x ≤ block (a.slice X (n+1)) A)
    (seen : obs q ⊔ obs y ≤ a.exterior X n P J)
    (small : a.interior X n A J ≤ obs q ⊔ obs (e ∘ y)) :
    ∀ᵐ b ∂(X.val.base.L (n+2)).μ.map q,
      Stable (cells (X.val.base.L (n+2)).μ q b) (obs x) (obs y) (obs (e ∘ y)) := by
  letI : StandardBorelSpace (X.val.base.L (n+2)).X := X.val.base.std _
  have step := a.grouped_regression X n P A J sat closed disj proper
  have sub : obs (e ∘ y) ≤ obs y := (he.comp (Measurable.of_comap_le le_rfl)).comap_le
  have trimmed := step.trim (a.exterior_le X n P J) seen (sup_le_sup le_rfl sub) small
  exact Stable.on_cells hq hx hy he (fun s hs => trimmed s (target s hs))

end Axis
end Dynamics.JointRotation.Join.Saturation.Inverse.Ordered
