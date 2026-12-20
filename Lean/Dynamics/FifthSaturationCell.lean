import Dynamics.FifthSaturationEnd
import Dynamics.FifthSquare

/-! The single-cell consequence of (11), without choosing versions of
the parameter kernels. Include all finite groups of last-axis planes
and in particular single planes in the same countable saturation.
A whole row and a whole column then share only their cell. The full
parameter of either sees that cell only through its own parameter. -/

open MeasureTheory Filter
open Dynamics.JointRotation.Plane.Shared
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Saturation.Inverse.Ordered

set_option maxHeartbeats 500000
variable {I : Type} {S : Scheme} (D : Layout S I)

def groupField (i : ℕ) (J : I ⊕ Finset I) : Field S (i+1) :=
  match J with
  | .inl j => .pull (D.last i j) .full
  | .inr s => .all fun j : s => .pull (D.last i j) .full

structure Rich (X : Obj D) : Prop where
  sat : Saturated D X
  groupSat : ∀ i J, (family D (fun _ => ⟨i+1,groupField D i J⟩)).Saturated X

theorem rich [Countable I] (A : Obj D) :
    ∃ X : Obj D, Nonempty (Map A.val X.val) ∧ Rich D X := by
  let t : (ℕ × Option ((Bool × I) ⊕ Finset I)) ⊕ (ℕ × (I ⊕ Finset I)) → Task S :=
    Sum.elim (target D) (fun v => ⟨v.1+1,groupField D v.1 v.2⟩)
  obtain ⟨r,hr⟩ := exists_surjective_nat
    ((ℕ × Option ((Bool × I) ⊕ Finset I)) ⊕ (ℕ × (I ⊕ Finset I)))
  obtain ⟨X,hX,h⟩ := Family.simultaneous (family D (t ∘ r)) (limits D (t ∘ r)).closed A
  have sat (c) : (family D (fun _ => t c)).Saturated X := by
    obtain ⟨n,rfl⟩ := hr c
    intro Y u _ x
    exact h (c := Y) u n x
  refine ⟨X,hX,?_,fun i J => sat (.inr (i,J))⟩
  rintro _ ⟨c,rfl⟩ Y u x
  exact @sat (.inl c) Y u 0 x

variable {D}
theorem Rich.stable {X Y : Obj D} (h : Rich D X) (u : Map X.val Y.val) (i : ℕ)
    (J : I ⊕ Finset I) :
    let H := groupField D i J
    let z := (u.arrow.proj (i+1)).map
    Stable (Y.val.base.L (i+1)).μ ((X.val.base.L (i+1)).m.comap z) (H.read Y.val)
      ((H.read X.val).comap z) := by
  intro H z
  rintro _ ⟨s,hs,rfl⟩
  let g := s.indicator (fun _ => (1:ℝ))
  have hg : MemLp g 2 (X.val.base.L (i+1)).μ := (memLp_const _).indicator hs
  have e : (z ⁻¹' s).indicator (fun _ => (1:ℝ)) = g ∘ z := by
    funext x
    simp only [g,Set.indicator,Function.comp_apply,Set.mem_preimage]
  rw [e]
  exact (Family.Saturated.real (D := family D (fun _ => ⟨i+1,H⟩))
    (b := X) (c := Y) (h.groupSat i J) u 0 hg).trans
    (realize (B := space X.val ⟨i+1,H⟩) (u.arrow.proj (i+1)).preserve
      (hg.integrable (by norm_num))).symm

namespace Axis
variable (a : Axis D) (X : Obj D) (n : ℕ) (c j : I)

/-- All observations of selected columns given a full row use only
their intersections with that row, with all labels retained. -/
theorem row_seen (h : Rich D X) (closed : a.ClosedTests) (ok : Legal D ∅ c)
    (J : I ⊕ Finset I) :
    Stable (X.val.base.L (n+2)).μ (a.slice X (n+1) c)
      ((groupField D n J).read (a.rolled X ∅ c))
      (((groupField D n J).read X.val).comap (a.row X (n+1) c)) := by
  have adm := a.admissible X ∅ c h.sat closed ok
  exact h.stable (Y := ⟨_,adm⟩) (a.retain X ∅ c) n J

abbrev rowP := (X.val.base.L (n+1)).H.comap (a.row X (n+1) c)
abbrev colP := (X.val.base.L (n+1)).H.comap (X.val.base.face (D.last (n+1) j))
abbrev colFull := (X.val.base.L (n+1)).m.comap (X.val.base.face (D.last (n+1) j))
abbrev meet := a.row X n c ∘ X.val.base.face (D.last (n+1) j)
abbrev meetP := (X.val.base.L n).H.comap (a.meet X n c j)
abbrev meetFull := (X.val.base.L n).m.comap (a.meet X n c j)

theorem meet_eq :
    a.meet X n c j = X.val.base.face (D.last n j) ∘ a.row X (n+1) c := by
  have h := a.commute_row X c (D.last n j)
  rw [a.liftLast] at h
  exact h.symm

theorem shared_cell (h : Rich D X) (closed : a.ClosedTests) (ok : Legal D ∅ c) :
    Stable (X.val.base.L (n+2)).μ (a.slice X (n+1) c) (colFull X n j)
      (a.meetFull X n c j) := by
  have hf := a.row_seen X n c h closed ok (.inl j)
  change Stable _ _ ((X.val.base.L (n+1)).m.comap (X.val.base.face (a.lift (D.last n j))))
    (((X.val.base.L n).m.comap (X.val.base.face (D.last n j))).comap (a.row X (n+1) c)) at hf
  rw [a.liftLast,MeasurableSpace.comap_comp,← a.meet_eq] at hf
  exact hf

theorem shared_param (h : Saturated D X) (closed : a.ClosedTests) (ok : Legal D ∅ c) :
    Stable (X.val.base.L (n+2)).μ (a.meetFull X n c j) (colP X n j)
      (a.meetP X n c j) := by
  have adm := a.admissible X ∅ c h closed ok
  have hs := h.stable (Y := ⟨_,adm⟩) (a.retain X ∅ c) (parameter_mem D n)
    (z := X.val.base.face (D.last (n+1) j)) (X.val.base.preserve (D.last (n+1) j))
  change Stable _ (a.meetFull X n c j)
    ((a.enlarged X ∅ n).comap (X.val.base.face (D.last (n+1) j))) (a.meetP X n c j) at hs
  rw [a.empty] at hs
  exact hs

theorem meetP_row : a.meetP X n c j ≤ a.rowP X n c := by
  unfold meetP
  rw [a.meet_eq,← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (X.property.restrictParam (D.last n j))

theorem meetP_col : a.meetP X n c j ≤ colP X n j := by
  unfold meetP meet
  rw [← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (X.property.restrictParam (a.first n c))

/-- The full conditional law of one column parameter given its intersecting
row uses only the cell parameter. All global information in the row may
be used by the conditioning test. -/
theorem column_given_row (h : Rich D X) (closed : a.ClosedTests) (ok : Legal D ∅ c) :
    Stable (X.val.base.L (n+2)).μ (colP X n j) (a.slice X (n+1) c)
      (a.meetP X n c j) := by
  have hr := a.shared_cell X n c j h closed ok
  have ht := a.shared_param X n c j h.sat closed ok
  have cm : colFull X n j ≤ (X.val.base.L (n+2)).m :=
    (X.val.base.preserve (D.last (n+1) j)).measurable.comap_le
  have rm : a.slice X (n+1) c ≤ (X.val.base.L (n+2)).m :=
    (X.val.base.preserve (a.first (n+1) c)).measurable.comap_le
  have vc : a.meetFull X n c j ≤ colFull X n j := by
    unfold meetFull meet
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (X.val.base.preserve (a.first n c)).measurable.comap_le
  have vr : a.meetFull X n c j ≤ a.slice X (n+1) c := by
    unfold meetFull
    rw [a.meet_eq,← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (X.val.base.preserve (D.last n j)).measurable.comap_le
  have uv : a.meetP X n c j ≤ a.meetFull X n c j :=
    MeasurableSpace.comap_mono (X.val.base.L n).sub
  have qc : colP X n j ≤ colFull X n j :=
    MeasurableSpace.comap_mono (X.val.base.L (n+1)).sub
  have r₁ := hr.reverse cm rm vc le_rfl
  have r₂ := ht.reverse (qc.trans cm) (vc.trans cm) (a.meetP_col X n c j) le_rfl
  rw [sup_eq_right.mpr vr] at r₁
  rw [sup_eq_right.mpr uv] at r₂
  exact fun s hs => (r₁ s (qc s hs)).trans (r₂ s hs)

/-- Thus row and column parameters are conditionally independent over
the parameter at their common cell. -/
theorem cell_independence (h : Rich D X) (closed : a.ClosedTests) (ok : Legal D ∅ c) :
    Stable (X.val.base.L (n+2)).μ (colP X n j) (a.rowP X n c) (a.meetP X n c j) :=
  (a.column_given_row X n c j h closed ok).trim
    (X.val.base.preserve (a.first (n+1) c)).measurable.comap_le
    (MeasurableSpace.comap_mono (X.val.base.L (n+1)).sub) (a.meetP_row X n c j) le_rfl

end Axis

namespace Data
variable {ι X K : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X}
  [IsProbabilityMeasure μ] {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ}
  [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K] [CompactSpace K]
  [TopologicalSpace.MetrizableSpace K] [SecondCountableTopology K] {code : X → K}
  {u : Ultrafilter ℕ} {s : Finset (Slots ι)}
  (A : Data μ U ρ code u s)

theorem legal_empty {c : Slots ι} (hc : c ∈ s) : Axis.Legal A.layout ∅ c := by
  refine ⟨Finset.not_mem_empty _,?_⟩
  change (Insert.insert c ∅ : Finset (Slots ι)) ⊂ s
  rw [Finset.insert_empty]
  refine ⟨Finset.singleton_subset_iff.mpr hc,fun h => ?_⟩
  have e := Finset.card_le_card h
  rw [Finset.card_singleton] at e
  exact (by norm_num : ¬ 3 ≤ (1 : ℕ)) (A.bad.2.1.trans e)

/-- All cell pairs at all levels of one ordered extension satisfy the
parameter independence consequence of (11). -/
theorem rich_saturation :
    ∃ B : Obj A.layout, Nonempty (Map A.raw B.val) ∧ Rich A.layout B ∧
      (∀ R c, Axis.Legal A.layout R c → Admissible A.layout (A.axis.rolled B R c)) ∧
      ∀ n c j, c ∈ s →
        Stable (B.val.base.L (n+2)).μ (Axis.colP B n j) (A.axis.rowP B n c)
          (A.axis.meetP B n c j) := by
  obtain ⟨B,e,h⟩ := rich A.layout A.start
  exact ⟨B,e,h,fun R c => A.axis.admissible B R c h.sat A.closed,
    fun n c j hc => A.axis.cell_independence B n c j h A.closed (A.legal_empty hc)⟩
end Data
end Dynamics.JointRotation.Join.Saturation.Inverse.Ordered
