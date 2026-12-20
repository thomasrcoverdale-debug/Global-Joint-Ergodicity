import Dynamics.AdvanceExtensionRoll

/-! Saturating ordered levels with two conditionings.

Each level is one standard Borel integrated probability space, on which
both the parameter field and the global field live. In particular the
outside field is the join of full lower faces with the earlier global,
without the full upper global. All the fields below use the same paths
and the same old-coordinate observation in the inverse limit. -/

open MeasureTheory Filter Topology
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Saturation.Inverse.Ordered

variable {S : Scheme}

/-- Integrated levels. The underlying diagram carries the parameter field. -/
structure Raw (S : Scheme) where
  base : S.Model
  label : ∀ i, MeasurableSpace (base.L i).X
  sub : ∀ i, label i ≤ (base.L i).m

structure Map (X Y : Raw S) where
  arrow : Scheme.Arrow X.base Y.base
  globalMap : ∀ i, Measurable[Y.label i, X.label i] (arrow.proj i).map

/-- Field expressions permit nested restrictions and joins, including
the global plus arbitrary families of observed states. -/
inductive Field (S : Scheme) : ℕ → Type 1
  | full {n} : Field S n
  | param {n} : Field S n
  | label {n} : Field S n
  | pull {n k} (f : S.edge n k) (H : Field S k) : Field S n
  | sup {n} (H K : Field S n) : Field S n
  | all {n} {J : Type} (H : J → Field S n) : Field S n

namespace Field
variable {i j : ℕ}

def read (X : Raw S) : {n : ℕ} → Field S n → MeasurableSpace (X.base.L n).X
  | n, .full => (X.base.L n).m
  | n, .param => (X.base.L n).H
  | n, .label => X.label n
  | _, .pull f H => (read X H).comap (X.base.face f)
  | _, .sup H K => read X H ⊔ read X K
  | _, .all H => ⨆ a, read X (H a)

theorem sub (X : Raw S) (H : Field S i) : H.read X ≤ (X.base.L i).m := by
  induction H with
  | full => exact le_rfl
  | param => exact (X.base.L _).sub
  | label => exact X.sub _
  | pull f _ ih =>
    exact (MeasurableSpace.comap_mono ih).trans (X.base.preserve f).measurable.comap_le
  | sup _ _ ha hb => exact sup_le ha hb
  | all _ ih => exact iSup_le ih

theorem mono {X Y : Raw S} (u : Map X Y) (H : Field S i) :
    (H.read X).comap (u.arrow.proj i).map ≤ H.read Y := by
  induction H with
  | full => exact (u.arrow.proj _).preserve.measurable.comap_le
  | param => exact (u.arrow.proj _).field.comap_le
  | label => exact (u.globalMap _).comap_le
  | pull f _ ih =>
    rw [read,read,MeasurableSpace.comap_comp]
    have hc := MeasurableSpace.comap_mono (g := Y.base.face f) ih
    rw [MeasurableSpace.comap_comp] at hc
    rw [show X.base.face f ∘ (u.arrow.proj _).map =
      (u.arrow.proj _).map ∘ Y.base.face f from funext (u.arrow.commute f)]
    exact hc
  | sup H K ha hb =>
    rw [read,read,MeasurableSpace.comap_sup]
    exact sup_le_sup ha hb
  | all _ ih =>
    rw [read,read,MeasurableSpace.comap_iSup]
    exact iSup_mono ih

end Field

namespace Tower
open Scheme.Tower
variable {A : ℕ → Raw S} (e : ∀ n, Map (A n) (A (n+1))) {i : ℕ}

abbrev links (n : ℕ) : Scheme.Arrow (A n).base (A (n+1)).base := (e n).arrow

def topObj : Raw S where
  base := apex (links e)
  label k := ⨆ n, ((A n).label k).comap (get (links e) k n)
  sub k := iSup_le fun n => (MeasurableSpace.comap_mono ((A n).sub k)).trans
    (get_pres (links e) k n).measurable.comap_le

def leg (n : ℕ) : Map (A n) (topObj e) where
  arrow := project (links e) n
  globalMap i := measurable_iff_comap_le.mpr
    (le_iSup (fun m => ((A m).label i).comap (get (links e) i m)) n)

/-- The same path space gives a filtration for every field expression. -/
def filtration (H : Field S i) : Filtration ℕ ((topObj e).base.L i).m where
  seq n := (H.read (A n)).comap (get (links e) i n)
  mono' := by
    apply monotone_nat_of_le_succ
    intro n
    have h := MeasurableSpace.comap_mono (g := get (links e) i (n+1)) (H.mono (e n))
    rw [MeasurableSpace.comap_comp,
      show ((e n).arrow.proj i).map ∘ get (links e) i (n+1) = get (links e) i n
        from funext fun x => x.property n] at h
    exact h
  le' n := (MeasurableSpace.comap_mono (H.sub (A n))).trans
    (get_pres (links e) i n).measurable.comap_le

theorem fields_limit (H : Field S i) :
    H.read (topObj e) = ⨆ n, (H.read (A n)).comap (get (links e) i n) := by
  induction H with
  | full => exact ambient_full (links e) _
  | param => rfl
  | label => rfl
  | pull f _ ih =>
    simp only [Field.read, ih, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
    rfl
  | sup H K ha hb =>
    simp only [Field.read, ha, hb, MeasurableSpace.comap_sup]
    exact le_antisymm (sup_le
      (iSup_le fun n => le_iSup_of_le n le_sup_left)
      (iSup_le fun n => le_iSup_of_le n le_sup_right))
      (iSup_le fun n => sup_le_sup
        (le_iSup (fun m => (H.read (A m)).comap (get (links e) _ m)) n)
        (le_iSup (fun m => (K.read (A m)).comap (get (links e) _ m)) n))
  | all _ ih =>
    simp only [Field.read, ih, MeasurableSpace.comap_iSup]
    exact iSup_comm

theorem order (H K : Field S i) (h : ∀ n, H.read (A n) ≤ K.read (A n)) :
    H.read (topObj e) ≤ K.read (topObj e) := by
  rw [fields_limit,fields_limit]
  exact iSup_mono fun n => MeasurableSpace.comap_mono (h n)

theorem equal (H K : Field S i) (h : ∀ n, H.read (A n) = K.read (A n)) :
    H.read (topObj e) = K.read (topObj e) :=
  le_antisymm (order e H K fun n => (h n).le) (order e K H fun n => (h n).ge)

theorem product {J : Type} [Fintype J] (P : Field S i) (R Q : J → Field S i)
    (qr : ∀ n j, (Q j).read (A n) ≤ (R j).read (A n))
    (qp : ∀ n j, (Q j).read (A n) ≤ P.read (A n))
    (h : ∀ n, ProductLaw ((A n).base.L i).μ (P.read (A n))
      (fun j => (R j).read (A n)) (fun j => (Q j).read (A n))) :
    ProductLaw ((topObj e).base.L i).μ (P.read (topObj e))
      (fun j => (R j).read (topObj e)) (fun j => (Q j).read (topObj e)) := by
  simp only [fields_limit]
  refine ProductLaw.limit (filtration e P) (fun j => filtration e (R j))
    (fun j => filtration e (Q j))
    (fun j n => MeasurableSpace.comap_mono (qr n j))
    (fun j n => MeasurableSpace.comap_mono (qp n j)) ?_
  intro n
  exact ProductLaw.pull (B := (A n).base.L i) ((leg e n).arrow.proj i).preserve
    (P.sub _) (fun j => (R j).sub _) (fun j => (Q j).sub _) (h n)

theorem regression (H : Field S i) (F K : (S.ground i).X → ℝ)
    (hf : Integrable F (S.ground i).μ)
    (h : ∀ n, ((A n).base.L i).μ[F ∘ (A n).base.observe i | H.read (A n)] =ᵐ[
      ((A n).base.L i).μ] K ∘ (A n).base.observe i) :
    ((topObj e).base.L i).μ[F ∘ (topObj e).base.observe i | H.read (topObj e)] =ᵐ[
      ((topObj e).base.L i).μ] K ∘ (topObj e).base.observe i := by
  rw [fields_limit]
  apply regression_limit (filtration e H)
  intro n
  have hp := ((leg e n).arrow.proj i).preserve
  have hi : Integrable (F ∘ (A n).base.observe i) ((A n).base.L i).μ :=
    (((A n).base.original i).integrable_comp hf.aestronglyMeasurable).mpr hf
  have hv : (topObj e).base.observe i =
      (A n).base.observe i ∘ ((leg e n).arrow.proj i).map :=
    (funext ((leg e n).arrow.obs i)).symm
  rw [hv]
  exact (transfer_ce (B := (A n).base.L i) hp (H.sub _) hi).trans
    (hp.quasiMeasurePreserving.ae_eq (h n))

end Tower

/-- All slots occur at each step. The chosen last and vertex maps are
arrows in the ordered diagram. The observed maps are on the original
ground spaces, so `fixed` may involve arbitrary original-coordinate
functions and any expressed conditioning field. -/
structure Layout (S : Scheme) (I : Type) where
  reference : I
  support : Finset I
  last : ∀ n, I → S.edge (n+1) n
  vertex : ∀ n, (Fin n → I) → S.edge n 0
  sameLabel : ∀ {i j}, S.edge i j → S.edge i j → Prop
  source : ∀ {i j}, S.edge i j → (S.ground i).X → (S.ground j).X
  fixed : ∀ {i}, Field S i → ((S.ground i).X → ℝ) → ((S.ground i).X → ℝ) → Prop

variable {I : Type} (D : Layout S I)

namespace Layout
def earlier (n : ℕ) : Field S (n+1) := .pull (D.last n D.reference) .label
def outside (n : ℕ) (j : I) : Field S (n+1) :=
  .sup (D.earlier n) (.all fun a : {a : I // a ∈ D.support ∧ a ≠ j} => .pull (D.last n a) .full)
def joint (n : ℕ) (j : I) : Field S (n+1) := .sup .param (D.outside n j)
/-- Auxiliary fields for the one-parent-at-a-time proof of roll admissibility. -/
def partialJoint (n : ℕ) (J : Finset I) : Field S (n+1) :=
  .sup .param (.all fun j : J => .pull (D.last n j) .full)
def observed (n : ℕ) (U : Set (Fin n → I)) : Field S n :=
  .sup .label (.all fun w : U => .pull (D.vertex n w) .full)
end Layout

/-- Every selection of suffix cells gives exactly the set of observed
vertices with unrestricted prefix. -/
def suffixCells (I : Type) (p s : ℕ) (J : Set (Fin s → I)) : Set (Fin (p+s) → I) :=
  {w | (fun i => w (Fin.natAdd p i)) ∈ J}

open Field

/-- Both product identities at any proper subfamily use the same full
lower planes, but the left and right conditioning fields differ. -/
def Planes (X : Raw S) (n : ℕ) (P : Field S (n+1)) (Q : Field S n) : Prop :=
  ∀ J : Finset I, (J ⊂ D.support) →
    ProductLaw (X.base.L (n+1)).μ (P.read X)
      (fun j : J => (pull (D.last n j) full).read X)
      (fun j : J => (pull (D.last n j) Q).read X)

/-- The one-plane law compares conditioning on the global label upstairs
and conditioning on the restricted label. -/
def FaceLaw (X : Raw S) {i j : ℕ} (f : S.edge i j) : Prop :=
  ProductLaw (X.base.L i).μ (X.label i)
    (fun _ : Unit => (pull f full).read X)
    (fun _ : Unit => (pull f label).read X)

/-- Equality of global restrictions on all events is stronger than equality
of their pulled-back sigma fields. This also encodes trivial time on globals. -/
def agree {X Y : Type} (f g : X → Y) : MeasurableSpace Y where
  MeasurableSet' t := f ⁻¹' t = g ⁻¹' t
  measurableSet_empty := rfl
  measurableSet_compl _ ht := by rw [Set.preimage_compl, Set.preimage_compl, ht]
  measurableSet_iUnion _ ht := by rw [Set.preimage_iUnion, Set.preimage_iUnion]; simp only [ht]

structure Admissible (X : Raw S) : Prop where
  original : ∀ {i j} (f : S.edge i j) x, D.source f (X.base.observe i x) =
    X.base.observe j (X.base.face f x)
  synchronize : ∀ {i j} (f g : S.edge i j), D.sameLabel f g →
    X.label j ≤ agree (X.base.face f) (X.base.face g)
  included : ∀ i, X.label i ≤ (X.base.L i).H
  restrictLabel : ∀ {i j} (f : S.edge i j), (pull f label).read X ≤ X.label i
  restrictParam : ∀ {i j} (f : S.edge i j), (pull f param).read X ≤ (X.base.L i).H
  generate : ∀ n, (D.observed n Set.univ).read X = (X.base.L n).m
  common : ∀ n j, (pull (D.last n j) label).read X = (D.earlier n).read X
  face : ∀ {i j} (f : S.edge i j), FaceLaw X f
  lower : ∀ n, Planes D X n (D.earlier n) label
  upper : ∀ n, Planes D X n param param
  regression : ∀ {i} (H : Field S i) F K, D.fixed H F K → Integrable F (S.ground i).μ →
    (X.base.L i).μ[F ∘ X.base.observe i | H.read X] =ᵐ[(X.base.L i).μ] K ∘ X.base.observe i

namespace Tower
open Scheme.Tower
variable {D} {A : ℕ → Raw S} (e : ∀ n, Map (A n) (A (n+1)))

theorem admissible (h : ∀ n, Admissible D (A n)) : Admissible D (topObj e) where
  original f x := (h 0).original f (x.val 0)
  synchronize f g hg := by
    apply iSup_le
    intro n
    rintro _ ⟨t,ht,rfl⟩
    have a : (A n).base.face f ⁻¹' t = (A n).base.face g ⁻¹' t :=
      (h n).synchronize f g hg t ht
    exact congrArg (fun z => get (links e) _ n ⁻¹' z) a
  included i := order e (i := i) label param fun n => (h n).included _
  restrictLabel f := order e (pull f label) label fun n => (h n).restrictLabel f
  restrictParam f := order e (pull f param) param fun n => (h n).restrictParam f
  generate i := equal e (D.observed i Set.univ) full fun n => (h n).generate i
  common i j := equal e (pull (D.last i j) label) (D.earlier i) fun n => (h n).common i j
  face f := product e label (fun _ : Unit => pull f full) (fun _ => pull f label)
    (fun n _ => MeasurableSpace.comap_mono ((A n).sub _))
    (fun n _ => (h n).restrictLabel f) (fun n => (h n).face f)
  lower i J hj := product e (D.earlier i)
    (fun j : J => pull (D.last i j) full) (fun j => pull (D.last i j) label)
    (fun n _ => MeasurableSpace.comap_mono ((A n).sub _))
    (fun n j => ((h n).common i j).le) (fun n => (h n).lower i J hj)
  upper i J hj := product e param
    (fun j : J => pull (D.last i j) full) (fun j => pull (D.last i j) param)
    (fun n _ => MeasurableSpace.comap_mono ((A n).base.L _).sub)
    (fun n j => (h n).restrictParam _) (fun n => (h n).upper i J hj)
  regression H F K hf hi := regression e H F K hi fun n => (h n).regression H F K hf hi

end Tower

abbrev Obj := {X : Raw S // Admissible D X}
abbrev Task (S : Scheme) := Σ i, Field S i

/-- The choices are countable even when the class of fixed regressions
is uncountable. The outside field includes the earlier label explicitly. -/
def target (c : ℕ × Option ((Bool × I) ⊕ Finset I)) : Task S :=
  match c with
  | (n,none) => ⟨n,param⟩
  | (n,some (.inl (false,j))) => ⟨n+1,D.outside n j⟩
  | (n,some (.inl (true,j))) => ⟨n+1,D.joint n j⟩

  | (n,some (.inr J)) => ⟨n+1,D.partialJoint n J⟩

def space (X : Raw S) (t : Task S) : Level :=
  {X.base.L t.1 with H := t.2.read X, sub := t.2.sub X}

instance spaceStd (X : Raw S) (t : Task S) : StandardBorelSpace (space X t).X :=
  inferInstanceAs (StandardBorelSpace (X.base.L t.1).X)

def proj {X Y : Raw S} (u : Map X Y) (t : Task S) : Link (space X t) (space Y t) where
  map := (u.arrow.proj t.1).map
  preserve := (u.arrow.proj t.1).preserve
  field := measurable_iff_comap_le.mpr (t.2.mono u)

def family (t : ℕ → Task S) : Family where
  Obj := Obj D
  level X k := space X.val (t k)
  Arrow X Y := Map X.val Y.val
  link u k := proj u (t k)
  id X := ⟨Scheme.identity X.val.base, fun _ => measurable_id⟩
  comp u v := ⟨Scheme.compose u.arrow v.arrow, fun i =>
    (u.globalMap i).comp (v.globalMap i)⟩
  composite u v k x := (Link.compose (proj u (t k)) (proj v (t k))
    (g := proj ⟨Scheme.compose u.arrow v.arrow, fun i =>
      (u.globalMap i).comp (v.globalMap i)⟩ (t k)) (fun _ => rfl) x).symm
  test X k := (countable_tests (space X.val (t k))).choose
  dense X k := (countable_tests (space X.val (t k))).choose_spec

theorem limits (t : ℕ → Task S) : (family D t).Limits := by
  intro A e
  change ℕ → Obj D at A
  change ∀ n, Map (A n).val (A (n+1)).val at e
  let e' : ∀ n, Map ((fun i => (A i).val) n) ((fun i => (A i).val) (n+1)) := e
  exact ⟨⟨Tower.topObj (A := fun n => (A n).val) e',
    Tower.admissible (A := fun n => (A n).val) e' fun n => (A n).property⟩,
    Tower.leg (A := fun n => (A n).val) e',
    fun n _ x => x.property n,fun k =>
      generated (Scheme.Tower.chain (Tower.links (A := fun n => (A n).val) e') (t k).1)
        (Scheme.Tower.law (Tower.links (A := fun n => (A n).val) e') (t k).1)
        (Scheme.Tower.get_pres (Tower.links (A := fun n => (A n).val) e') (t k).1)⟩

/-- Simultaneous saturation on the three named fields and all finite partial joins of a single object.
The arrow here has one projection per level, shared by all its fields. -/
def Saturated (X : Obj D) : Prop :=
  ∀ t ∈ Set.range (target D), ∀ {Y : Obj D} (u : Map X.val Y.val)
    (x : Space (space X.val t)),
    Saturation.proj (space Y.val t) ((proj u t).pull x) =
      (proj u t).pull (Saturation.proj (space X.val t) x)

theorem saturated [Countable I] (A : Obj D) :
    ∃ X : Obj D, Nonempty (Map A.val X.val) ∧ Saturated D X := by
  obtain ⟨r,hr⟩ := exists_surjective_nat (ℕ × Option ((Bool × I) ⊕ Finset I))
  obtain ⟨X,hX,sat⟩ := Family.simultaneous (family D (target D ∘ r))
    (limits D (target D ∘ r)).closed A
  refine ⟨X,hX,?_⟩
  rintro _ ⟨c,rfl⟩ Y u x
  obtain ⟨n,rfl⟩ := hr c
  exact sat (c := Y) u n x

namespace Saturated
variable {D} {X Y : Obj D} (h : Saturated D X)
include h

theorem named (t : Task S) (ht : t ∈ Set.range (target D)) :
    (family D (fun _ => t)).Saturated X :=
  fun u _ x => h t ht u x

/-- Identity (10) for every complex square-integrable full-level test. -/
theorem conditional (u : Map X.val Y.val) {i : ℕ} {H : Field S i}
    (ht : (⟨i,H⟩ : Task S) ∈ Set.range (target D))
    {g : (X.val.base.L i).X → ℂ} (hg : MemLp g 2 (X.val.base.L i).μ) :
    (Y.val.base.L i).μ[g ∘ (u.arrow.proj i).map | H.read Y.val] =ᵐ[(Y.val.base.L i).μ]
      ((X.val.base.L i).μ[g | H.read X.val]) ∘ (u.arrow.proj i).map :=
  Family.Saturated.conditional (D := family D (fun _ => ⟨i,H⟩))
    (b := X) (c := Y) (h.named _ ht) u 0 hg

open Dynamics.JointRotation.Plane.Shared in
theorem stable (u : Map X.val Y.val) {i : ℕ} {H : Field S i}
    (ht : (⟨i,H⟩ : Task S) ∈ Set.range (target D))
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {z : Ω → (Y.val.base.L i).X} (hz : MeasurePreserving z μ (Y.val.base.L i).μ) :
    Stable μ ((X.val.base.L i).m.comap ((u.arrow.proj i).map ∘ z))
      ((H.read Y.val).comap z) ((H.read X.val).comap ((u.arrow.proj i).map ∘ z)) := by
  rintro _ ⟨s,hs,rfl⟩
  let g := s.indicator (fun _ => (1:ℝ))
  have hg : MemLp g 2 (X.val.base.L i).μ := (memLp_const _).indicator hs
  have he : (((u.arrow.proj i).map ∘ z) ⁻¹' s).indicator (fun _ => (1:ℝ)) =
      g ∘ (u.arrow.proj i).map ∘ z := by
    funext x
    simp only [g,Set.indicator,Function.comp_apply,Set.mem_preimage]
  rw [he]
  exact (Family.Saturated.promote (D := family D (fun _ => ⟨i,H⟩))
    (b := X) (c := Y) (h.named _ ht) u 0 hg hz).trans
      (realize (B := space X.val ⟨i,H⟩) ((u.arrow.proj i).preserve.comp hz)
        (hg.integrable (by norm_num))).symm
end Saturated

theorem partialJoint_mem (i : ℕ) (J : Finset I) :
    (⟨i+1,D.partialJoint i J⟩ : Task S) ∈ Set.range (target D) :=
  ⟨(i,some (.inr J)),rfl⟩

theorem parameter_mem (i : ℕ) : (⟨i,param⟩ : Task S) ∈ Set.range (target D) :=
  ⟨(i,none),rfl⟩

theorem outside_mem (i : ℕ) (j : I) :
    (⟨i+1,D.outside i j⟩ : Task S) ∈ Set.range (target D) :=
  ⟨(i,some (.inl (false,j))),rfl⟩

theorem joint_mem (i : ℕ) (j : I) :
    (⟨i+1,D.joint i j⟩ : Task S) ∈ Set.range (target D) :=
  ⟨(i,some (.inl (true,j))),rfl⟩

end Dynamics.JointRotation.Join.Saturation.Inverse.Ordered
