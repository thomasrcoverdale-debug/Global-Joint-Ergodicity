import Dynamics.FifthSaturation

/-! A one-row induction for admissibility of rolls.

Saturate all finite partial joins of planes with the parameter, in
addition to the named fields in (10). There are still countably many.
When a parent is added, expose its entire row. Its part inside the
selected planes is already in their refined parameters. The single
exchange below works for every proper set of planes, including the
empty set, so it needs neither a simultaneous enumeration of missing
slices nor a projection argument. -/

open MeasureTheory Filter
open Dynamics.JointRotation.Plane.Shared
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Saturation.Inverse

section Row
variable {Ω J : Type} [Fintype J]
  {P C T : MeasurableSpace Ω} {R Q B : J → MeasurableSpace Ω} [m : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]


/-- Add a single whole row C. The trace B j of that row on plane j is
simultaneously available from the row and from the plane. -/
theorem ProductLaw.add_row (law : ProductLaw μ P R Q) (hp : P ≤ m)
    (hc : C ≤ m) (hr : ∀ j, R j ≤ m) (hq : ∀ j, Q j ≤ R j) (qp : ∀ j, Q j ≤ P)
    (br : ∀ j, B j ≤ R j) (bc : ∀ j, B j ≤ C)
    (ht : T ≤ P ⊔ ⨆ j, Q j ⊔ B j) (hs : Stable μ C (P ⊔ ⨆ j, R j) T) :
    ProductLaw μ (P ⊔ C) R (fun j => Q j ⊔ B j) := by
  let A := fun j => Q j ⊔ B j
  have ar (j) : A j ≤ R j := sup_le (hq j) (br j)
  have eq : P ⊔ (⨆ j, A j) ⊔ C = P ⊔ C :=
    le_antisymm (sup_le (sup_le le_sup_left
      (iSup_le fun j => sup_le_sup (qp j) (bc j))) le_sup_right)
      (sup_le_sup le_sup_left le_rfl)
  intro F hm hb
  have fo : StronglyMeasurable[P ⊔ ⨆ j, R j] (∏ j, F j) :=
    Finset.stronglyMeasurable_prod' _ fun j _ =>
      (hm j).mono ((le_iSup R j).trans le_sup_right)
  have fi := integrable_prod_bounded (fun j => (hm j).mono (hr j)) hb
  rw [← eq]
  exact (missing_step (sup_le hp (iSup_le hr)) hc
    (sup_le_sup le_rfl (iSup_mono ar)) ht hs fo fi).trans
      (law.refine_planes hp hr (fun _ => le_sup_left) ar F hm hb)

end Row

namespace Ordered
open Field
variable {I : Type} {S : Scheme} {D : Layout S I}

/-- A bare diagram leaves the constraints to Ordered.Admissible.
The lift fixes the new first axis, and first projects onto a retained row.
All these conditions are equations of the *indexing* maps. -/
structure Axis (D : Layout S I) where
  ground_map : ∀ {i j} (f : S.edge i j), MeasurePreserving (D.source f) (S.ground i).μ (S.ground j).μ
  bareMap : ∀ {i j} (f : S.edge i j), ¬ S.fieldMap f
  bareBox : ∀ i d j fs, ¬ S.boxes i d j fs
  bareJoin : ∀ i b d j fs bs, ¬ S.joins i b d j fs bs
  bareFixed : ∀ i F K, ¬ S.fixed i F K
  lift : ∀ {i j}, S.edge i j → S.edge (i+1) (j+1)
  first : ∀ n, I → S.edge (n+1) n
  liftId : ∀ i, lift (S.id i) = S.id (i+1)
  liftComp : ∀ {i j k} (f : S.edge i j) (g : S.edge j k),
    lift (S.comp f g) = S.comp (lift f) (lift g)
  commute : ∀ {i j} (f : S.edge i j) (c : I),
    S.comp (first i c) f = S.comp (lift f) (first j c)
  liftLast : ∀ n j, lift (D.last n j) = D.last (n+1) j
  firstZero : ∀ c, first 0 c = D.last 0 c
  liftVertex : ∀ i w, ∃ v c,
    D.vertex (i+1) w = S.comp (lift (D.vertex i v)) (first 0 c)
  same : ∀ {i j} (f g : S.edge i j), D.sameLabel f g → D.sameLabel (lift f) (lift g)

namespace Axis
variable (a : Axis D) (X : Obj D) (R : Finset I) (c : I)

abbrev row (i : ℕ) (j : I) := X.val.base.face (a.first i j)

def slice (i : ℕ) (j : I) : MeasurableSpace (X.val.base.L (i+1)).X :=
  (X.val.base.L i).m.comap (a.row X i j)

def enlarged (i : ℕ) : MeasurableSpace (X.val.base.L (i+1)).X :=
  (X.val.base.L (i+1)).H ⊔ ⨆ j : R, a.slice X i j

theorem enlarged_le (i : ℕ) : a.enlarged X R i ≤ (X.val.base.L (i+1)).m :=
  sup_le (X.val.base.L _).sub (iSup_le fun _ => (X.val.base.preserve _).measurable.comap_le)

theorem empty (i : ℕ) : a.enlarged X ∅ i = (X.val.base.L (i+1)).H := by
  refine le_antisymm (sup_le le_rfl (iSup_le ?_)) le_sup_left
  exact fun j => False.elim (Finset.not_mem_empty _ j.property)

theorem insert (i : ℕ) :
    a.enlarged X (Insert.insert c R) i = a.enlarged X R i ⊔ a.slice X i c := by
  unfold enlarged
  rw [sup_assoc]
  congr 1
  apply le_antisymm
  · apply iSup_le
    rintro ⟨j,hj⟩
    rcases Finset.mem_insert.mp hj with rfl|h
    · exact le_sup_right
    · exact (le_iSup (fun k : R => a.slice X i k) ⟨j,h⟩).trans le_sup_left
  · exact sup_le (iSup_le fun j => le_iSup (fun k : (Insert.insert c R : Finset I) =>
      a.slice X i k) ⟨j,Finset.mem_insert_of_mem j.property⟩)
      (le_iSup (fun k : (Insert.insert c R : Finset I) => a.slice X i k)
        ⟨c,Finset.mem_insert_self _ _⟩)

theorem commute_row {i j} (f : S.edge i j) :
    X.val.base.face f ∘ a.row X i c = a.row X j c ∘ X.val.base.face (a.lift f) := by
  funext x
  exact (X.val.base.compose _ _ _).symm.trans
    ((congrArg (fun e => X.val.base.face e x) (a.commute f c)).trans
      (X.val.base.compose _ _ _))

def level (i : ℕ) : Level :=
  {X.val.base.L (i+1) with H := a.enlarged X R i, sub := a.enlarged_le X R i}

def model : S.Model where
  L := a.level X R
  std i := inferInstanceAs (StandardBorelSpace (X.val.base.L (i+1)).X)
  observe i := X.val.base.observe i ∘ a.row X i c
  original i := (X.val.base.original i).comp (X.val.base.preserve _)
  face f := X.val.base.face (a.lift f)
  preserve f := X.val.base.preserve (a.lift f)
  refl i x := by rw [a.liftId]; exact X.val.base.refl _ x
  compose f g x := by rw [a.liftComp]; exact X.val.base.compose _ _ x
  respects f h := (a.bareMap f h).elim
  boxes_meas i d j fs h := (a.bareBox i d j fs h).elim
  product i d j fs h := (a.bareBox i d j fs h).elim
  generates i b d j fs bs h := (a.bareJoin i b d j fs bs h).elim
  reg i F K h := (a.bareFixed i F K h).elim

def rolled : Raw S where
  base := a.model X R c
  label i := X.val.label (i+1)
  sub i := X.val.sub (i+1)

def retain : Map X.val (a.rolled X R c) where
  arrow := {
    proj := fun i => ⟨a.row X i c, X.val.base.preserve _,
      measurable_iff_comap_le.mpr ((X.property.restrictParam (a.first i c)).trans (show _ ≤ a.enlarged X R i from le_sup_left))⟩
    obs := fun _ _ => rfl
    commute := fun f x => congrFun (a.commute_row X c f) x
  }
  globalMap i := measurable_iff_comap_le.mpr (X.property.restrictLabel (a.first i c))

end Axis

/-- Adjoining the projected old object to the parameters of any extension
of a saturated object preserves the second product identity. -/
theorem Saturated.adjoin {X Y : Obj D} (sat : Saturated D X) (u : Map X.val Y.val)
    (i : ℕ) (J : Finset I) (hj : J ⊂ D.support) :
    let L := Y.val.base.L
    let C := fun n => (X.val.base.L n).m.comap (u.arrow.proj n).map
    ProductLaw (L (i+1)).μ ((L (i+1)).H ⊔ C (i+1))
      (fun j : J => (L i).m.comap (Y.val.base.face (D.last i j)))
      (fun j : J => ((L i).H ⊔ C i).comap (Y.val.base.face (D.last i j))) := by
  intro L C
  let f := fun j : J => Y.val.base.face (D.last i j)
  let B := fun j => (C i).comap (f j)
  let Q := fun j => (L i).H.comap (f j)
  let R := fun j => (L i).m.comap (f j)
  let T := ((D.partialJoint i J).read X.val).comap (u.arrow.proj (i+1)).map
  letI : MeasurableSpace (L (i+1)).X := (L (i+1)).m
  letI : MeasurableSpace (L i).X := (L i).m
  have trace (j : J) : B j = ((X.val.base.L i).m.comap
      (X.val.base.face (D.last i j))).comap (u.arrow.proj (i+1)).map := by
    unfold B C f
    rw [MeasurableSpace.comap_comp,MeasurableSpace.comap_comp,
      show X.val.base.face (D.last i j) ∘ (u.arrow.proj (i+1)).map =
        (u.arrow.proj i).map ∘ Y.val.base.face (D.last i j) from
          funext (u.arrow.commute (D.last i j))]
  have ht : T ≤ (L (i+1)).H ⊔ ⨆ j, Q j ⊔ B j := by
    unfold T Layout.partialJoint
    simp only [Field.read,MeasurableSpace.comap_sup,MeasurableSpace.comap_iSup]
    refine sup_le_sup (u.arrow.proj (i+1)).field.comap_le (iSup_mono fun j => ?_)
    rw [← trace]
    exact le_sup_right
  have hs : Stable (L (i+1)).μ (C (i+1)) ((L (i+1)).H ⊔ ⨆ j, R j) T := by
    have h := sat.stable (Y := Y) u (partialJoint_mem D i J)
      (MeasurePreserving.id (L (i+1)).μ)
    simp only [Function.comp_id,MeasurableSpace.comap_id] at h
    exact h
  simp only [MeasurableSpace.comap_sup]
  apply ProductLaw.add_row (Q := Q) (B := B) (R := R)
    (Y.property.upper i J hj) (L _).sub (u.arrow.proj _).preserve.measurable.comap_le
    (fun j => (Y.val.base.preserve (D.last i j)).measurable.comap_le)
    (fun _ => MeasurableSpace.comap_mono (L i).sub)
    (fun j => Y.property.restrictParam (D.last i j))
    (fun _ => MeasurableSpace.comap_mono (u.arrow.proj i).preserve.measurable.comap_le)
    _ ht hs
  intro j
  rw [trace]
  exact MeasurableSpace.comap_mono (X.val.base.preserve (D.last i j)).measurable.comap_le

namespace Axis
variable (a : Axis D) (X : Obj D) (R : Finset I) (c : I)

def Upper : Prop :=
  ∀ i (J : Finset I), J ⊂ D.support →
    ProductLaw (X.val.base.L (i+2)).μ (a.enlarged X R (i+1))
      (fun j : J => (X.val.base.L (i+1)).m.comap (X.val.base.face (D.last (i+1) j)))
      (fun j : J => (a.enlarged X R i).comap (X.val.base.face (D.last (i+1) j)))

theorem upper_empty : a.Upper X ∅ := by
  intro i J hj
  simp only [a.empty]
  exact X.property.upper (i+1) J hj

theorem upper_insert (sat : Saturated D X) (adm : Admissible D (a.rolled X R c)) :
    a.Upper X (Insert.insert c R) := by
  intro i J hj
  have h := sat.adjoin (Y := ⟨_,adm⟩) (a.retain X R c) i J hj
  change ProductLaw (X.val.base.L (i+2)).μ (a.enlarged X R (i+1) ⊔ a.slice X (i+1) c)
    (fun j : J => (X.val.base.L (i+1)).m.comap (X.val.base.face (a.lift (D.last i j))))
    (fun j : J => (a.enlarged X R i ⊔ a.slice X i c).comap
      (X.val.base.face (a.lift (D.last i j)))) at h
  simp only [a.liftLast,← a.insert] at h
  exact h

theorem gen (i : ℕ) :
    (D.observed i Set.univ).read (a.rolled X R c) = ((a.rolled X R c).base.L i).m := by
  refine le_antisymm (Field.sub _ _) ?_
  change (X.val.base.L (i+1)).m ≤ X.val.label (i+1) ⊔
    ⨆ v : (Set.univ : Set (Fin i → I)), (X.val.base.L 1).m.comap
      (X.val.base.face (a.lift (D.vertex i v)))
  rw [← X.property.generate]
  refine sup_le_sup le_rfl (iSup_le ?_)
  intro w
  obtain ⟨v,b,hv⟩ := a.liftVertex i w
  apply le_iSup_of_le (⟨v,Set.mem_univ _⟩ : (Set.univ : Set (Fin i → I)))
  change (X.val.base.L 0).m.comap (X.val.base.face (D.vertex (i+1) w)) ≤ _
  rw [hv,show X.val.base.face (S.comp (a.lift (D.vertex i v)) (a.first 0 b)) =
    X.val.base.face (a.first 0 b) ∘ X.val.base.face (a.lift (D.vertex i v))
      from funext (X.val.base.compose _ _),← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (X.val.base.preserve _).measurable.comap_le

theorem param_map {i j} (f : S.edge i j) :
    (a.enlarged X R j).comap (X.val.base.face (a.lift f)) ≤ a.enlarged X R i := by
  unfold enlarged
  rw [MeasurableSpace.comap_sup,MeasurableSpace.comap_iSup]
  refine sup_le_sup (X.property.restrictParam (a.lift f)) (iSup_mono ?_)
  intro k
  unfold slice
  rw [MeasurableSpace.comap_comp,← a.commute_row X k f,← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (X.val.base.preserve f).measurable.comap_le

/-- Lift an old expression to the shifted array. In particular the full
field at each new vertex is the entire first-axis tuple at that vertex. -/
def reindex : {i : ℕ} → Field S i → Field S (i+1)
  | _,.full => .full
  | _,.label => .label
  | i,.param => .sup .param (.all fun j : R => .pull (a.first i j) .full)
  | _,.pull f H => .pull (a.lift f) (reindex H)
  | _,.sup F G => .sup (reindex F) (reindex G)
  | _,.all F => .all fun j => reindex (F j)

theorem reindex_read {i : ℕ} (H : Field S i) :
    (a.reindex R H).read X.val = H.read (a.rolled X R c) := by
  induction H with
  | full | label | param => rfl
  | pull f H ih => rw [reindex,Field.read,ih]; rfl
  | sup F G hf hg => rw [reindex,Field.read,hf,hg]; rfl
  | all F hf => simp only [reindex,Field.read,hf]

/-- Closure of the *list of prescribed original tests* under row restriction.
A bounded test of the zero-level parameter is allowed separately. No
conditional-law assertion is made about the new objects here. -/
def ClosedTests : Prop :=
  ∀ {i} (H : Field S i) F K, D.fixed H F K →
    (i = 0 ∧ H = param ∧ StronglyMeasurable F ∧ ∃ b : ℝ, ∀ x, ‖F x‖ ≤ b) ∨
    ∀ (U : Finset I) (j : I), D.fixed (a.reindex U H)
      (F ∘ D.source (a.first i j)) (K ∘ D.source (a.first i j))

end Axis

section One
variable {Ω J : Type} [Fintype J] {P : MeasurableSpace Ω} {R Q : J → MeasurableSpace Ω}
  [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem one_test (law : ProductLaw μ P R Q) (hq : ∀ j, Q j ≤ m) (j : J)
    (g : Ω → ℝ) (hm : StronglyMeasurable[R j] g) (hb : ∃ b : ℝ, ∀ x, ‖g x‖ ≤ b) :
    μ[g|P] =ᵐ[μ] μ[g|Q j] := by
  let F := fun k : J => if k = j then g else (1 : Ω → ℝ)
  have hF (k) : StronglyMeasurable[R k] (F k) := by
    by_cases h : k = j
    · subst k; simpa only [F,if_true] using hm
    · simpa only [F,if_neg h] using
        (show StronglyMeasurable[R k] (fun _ : Ω => (1:ℝ)) from stronglyMeasurable_const)
  have bF (k) : ∃ b : ℝ, ∀ᵐ x ∂μ, ‖F k x‖ ≤ b := by
    by_cases h : k = j
    · obtain ⟨b,hb⟩ := hb
      exact ⟨b,ae_of_all _ fun x => by simpa [F,h] using hb x⟩
    · exact ⟨1,ae_of_all _ fun x => by simp [F,h]⟩
  have prod : ∏ k, F k = g := by simp [F]
  have prod' : ∏ k, μ[F k | Q k] = μ[g | Q j] := by
    rw [Finset.prod_eq_single j]
    · simp [F]
    · intro k _ hk
      simp only [F,if_neg hk]
      exact condExp_const (hq k) 1
    · simp
  simpa only [prod,prod'] using law F hF bF

end One

namespace Axis
variable (a : Axis D) (X : Obj D) (R : Finset I) (c : I)

/-- A legal parent choice leaves out the retained row and at least one
other row, exactly the proper-family hypothesis at level one. -/
def Legal (D : Layout S I) (R : Finset I) (c : I) : Prop :=
  c ∉ R ∧ (Insert.insert c R : Finset I) ⊂ D.support

theorem zero_test (ok : Legal D R c) (g : (X.val.base.L 0).X → ℝ)
    (hm : StronglyMeasurable g) (hb : ∃ b : ℝ, ∀ x, ‖g x‖ ≤ b) :
    (X.val.base.L 1).μ[g ∘ a.row X 0 c | a.enlarged X R 0] =ᵐ[(X.val.base.L 1).μ]
      (X.val.base.L 1).μ[g ∘ a.row X 0 c |
        (X.val.base.L 0).H.comap (a.row X 0 c)] := by
  let J : Finset I := Insert.insert c R
  let t : J := ⟨c,Finset.mem_insert_self _ _⟩
  let L := X.val.base.L
  let P := (L 1).H
  let E := fun j : I => (L 0).H.comap (a.row X 0 j)
  let B := fun j : J => if j.val = c then E c else a.slice X 0 j
  letI : MeasurableSpace (L 1).X := (L 1).m
  have law : ProductLaw (L 1).μ P (fun j : J => a.slice X 0 j)
      (fun j : J => E j) := by
    simp only [slice,E,row,a.firstZero]
    exact X.property.upper 0 J ok.2
  have lower (j) : E j ≤ a.slice X 0 j := MeasurableSpace.comap_mono (L 0).sub
  have le₁ (j : J) : E j ≤ B j := by
    unfold B
    split
    · rename_i h; rw [h]
    · exact lower _
  have le₂ (j : J) : B j ≤ a.slice X 0 j := by
    unfold B
    split
    · rename_i h; rw [h]; exact lower _
    · exact le_rfl
  have le₃ (j : J) : a.slice X 0 j ≤ (L 1).m :=
    (X.val.base.preserve (a.first 0 j)).measurable.comap_le
  have eq : P ⊔ ⨆ j, B j = a.enlarged X R 0 := by
    refine le_antisymm (sup_le le_sup_left (iSup_le ?_)) (sup_le_sup le_rfl (iSup_le ?_))
    · intro j
      unfold B
      split
      · exact (X.property.restrictParam (a.first 0 c)).trans le_sup_left
      · rename_i h
        have hj := (Finset.mem_insert.mp j.property).resolve_left h
        exact (le_iSup (fun r : R => a.slice X 0 r) ⟨j,hj⟩).trans le_sup_right
    · intro j
      apply le_iSup_of_le (⟨j,Finset.mem_insert_of_mem j.property⟩ : J)
      have h : j.val ≠ c := fun h => ok.1 (h ▸ j.property)
      simp only [B,if_neg h,le_refl]
  have law' := law.refine_planes (L 1).sub le₃ le₁ le₂
  have h := one_test law' (fun j => (le₂ j).trans (le₃ j)) t (g ∘ a.row X 0 c)
    (hm.comp_measurable (Measurable.of_comap_le le_rfl))
    (hb.imp fun _ he x => he _)
  rw [eq,show B t = E c by simp [B,t]] at h
  exact h

theorem fixed (closed : a.ClosedTests) (ok : Legal D R c) {i : ℕ}
    (H : Field S i) F K (hf : D.fixed H F K) (hi : Integrable F (S.ground i).μ) :
    ((a.rolled X R c).base.L i).μ[F ∘ (a.rolled X R c).base.observe i |
      H.read (a.rolled X R c)] =ᵐ[((a.rolled X R c).base.L i).μ]
      K ∘ (a.rolled X R c).base.observe i := by
  have hp := X.val.base.preserve (a.first i c)
  have hF := ((X.val.base.original i).integrable_comp hi.aestronglyMeasurable).mpr hi
  rcases closed H F K hf with ⟨rfl,rfl,hm,hb⟩|hr
  · have h := a.zero_test X R c ok (F ∘ X.val.base.observe 0)
      (hm.comp_measurable (X.val.base.original 0).measurable)
      (hb.imp fun _ he x => he _)
    exact h.trans ((transfer_ce (B := X.val.base.L 0) hp (X.val.base.L 0).sub hF).trans
      (hp.quasiMeasurePreserving.ae_eq (X.property.regression param F K hf hi)))
  · have e : (a.rolled X R c).base.observe i =
        D.source (a.first i c) ∘ X.val.base.observe (i+1) :=
      (funext (X.property.original (a.first i c))).symm
    have p : Integrable (F ∘ D.source (a.first i c)) (S.ground (i+1)).μ := by
      have h : MeasurePreserving (D.source (a.first i c)) (S.ground (i+1)).μ
          (S.ground i).μ := by
        exact a.ground_map (a.first i c)
      exact (h.integrable_comp hi.aestronglyMeasurable).mpr hi
    rw [e,← reindex_read]
    exact X.property.regression _ _ _ (hr R c) p

/-- All admissibility conditions except the upper product have direct
geometric proofs, with the level-zero regression coming from the old (9). -/
theorem assemble (closed : a.ClosedTests) (ok : Legal D R c) (upper : a.Upper X R) :
    Admissible D (a.rolled X R c) where
  original f x := (X.property.original f (a.row X _ c x)).trans
    (congrArg (X.val.base.observe _) (congrFun (a.commute_row X c f) x))
  synchronize f g h := X.property.synchronize _ _ (a.same f g h)
  included i := (X.property.included (i+1)).trans (show _ ≤ a.enlarged X R i from le_sup_left)
  restrictLabel f := X.property.restrictLabel (a.lift f)
  restrictParam f := a.param_map X R f
  generate i := a.gen X R c i
  common i j := by
    change (X.val.label (i+1)).comap (X.val.base.face (a.lift (D.last i j))) =
      (X.val.label (i+1)).comap (X.val.base.face (a.lift (D.last i D.reference)))
    rw [a.liftLast,a.liftLast]
    exact X.property.common (i+1) j
  face f := X.property.face (a.lift f)
  lower i J hj := by
    change ProductLaw (X.val.base.L (i+2)).μ
      ((X.val.label (i+1)).comap (X.val.base.face (a.lift (D.last i D.reference))))
      (fun j : J => (X.val.base.L (i+1)).m.comap (X.val.base.face (a.lift (D.last i j))))
      (fun j : J => (X.val.label (i+1)).comap (X.val.base.face (a.lift (D.last i j))))
    simp only [a.liftLast]
    exact X.property.lower (i+1) J hj
  upper i J hj := by
    change ProductLaw (X.val.base.L (i+2)).μ (a.enlarged X R (i+1))
      (fun j : J => (X.val.base.L (i+1)).m.comap (X.val.base.face (a.lift (D.last i j))))
      (fun j : J => (a.enlarged X R i).comap (X.val.base.face (a.lift (D.last i j))))
    simp only [a.liftLast]
    exact upper i J hj
  regression := a.fixed X R c closed ok

/-- Simultaneous induction in the number of parents and all levels. At each
step the smaller roll retaining the new parent has already been certified.
No assumption of stability for an unverified roll is used. -/
theorem admissible (sat : Saturated D X) (closed : a.ClosedTests) (ok : Legal D R c) :
    Admissible D (a.rolled X R c) := by
  induction R using Finset.induction_on generalizing c with
  | empty => exact a.assemble X ∅ c closed ok (a.upper_empty X)
  | @insert b R hb ih =>
    have small : Legal D R b := ⟨hb,⟨fun _ h => ok.2.1 (Finset.mem_insert_of_mem h),fun h => ok.1 (h (ok.2.1 (Finset.mem_insert_self _ _)))⟩⟩
    exact a.assemble X _ c closed ok (a.upper_insert X R b sat (ih b small))

end Axis
end Ordered
end Dynamics.JointRotation.Join.Saturation.Inverse
