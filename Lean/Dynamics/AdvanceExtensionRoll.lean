import Dynamics.JoinConditional
import Dynamics.JSpecCompact
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Dynamics.AdvanceExtensionTransfer
import Dynamics.AdvanceSquareRegression
import Dynamics.AdvanceExtensionLaw
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

-- Source module Dynamics.AdvanceExtension
section
/-! Countable inverse limits for the standard Borel levels in §4.
The factor maps need only be measurable. We first code every level in Cantor space.
The joint law of every adjacent pair of codes is eventually constant in the
finite approximations. This keeps the limit on the actual compatibility equations
without needing the graph of a measurable map to be closed. -/
open MeasureTheory MeasurableSpace Filter Topology
open scoped Classical
noncomputable section

namespace Dynamics.JointRotation.Join.Saturation.Inverse

abbrev Bits := ℕ → Bool
abbrev Codes := ℕ → Bits
abbrev window (j : ℕ) (z : Codes) := (z j, z (j+1))
theorem window_cont (j : ℕ) : Continuous (window j) :=
  (continuous_apply j).prodMk (continuous_apply (j+1))

variable {A : ℕ → Level} (e : ∀ n, Link (A n) (A (n+1)))

/-- Compatible paths satisfy the factor equations everywhere. -/
def paths : Set (∀ n, (A n).X) := {x | ∀ n, (e n).map (x (n+1)) = x n}

abbrev Path := ↥(paths e)
abbrev atStage (n : ℕ) (x : Path e) := x.val n

theorem atStage_meas (n : ℕ) : Measurable (atStage e n) :=
  (measurable_pi_apply n).comp measurable_subtype_coe

variable [∀ n, StandardBorelSpace (A n).X]

theorem paths_meas : MeasurableSet (paths e) := by
  unfold paths
  rw [Set.setOf_forall]
  apply MeasurableSet.iInter
  intro n
  letI := upgradeStandardBorel (A n).X
  have h (j) : Measurable (fun x : ∀ k, (A k).X => x j) := measurable_pi_apply j
  exact StronglyMeasurable.measurableSet_eq_fun
    ((e n).preserve.measurable.comp (h (n+1))).stronglyMeasurable (h n).stronglyMeasurable

instance path_std : StandardBorelSpace (Path e) := (paths_meas e).standardBorel

variable (A) in
abbrev code (n : ℕ) := mapNatBool (A n).X

variable (A) in
theorem code_emb (n : ℕ) : MeasurableEmbedding (code A n) :=
  (measurable_mapNatBool _).measurableEmbedding (injective_mapNatBool _)

def step (n : ℕ) (x : (A (n+1)).X) := (code A n ((e n).map x), code A (n+1) x)
theorem step_emb (n : ℕ) : MeasurableEmbedding (step e n) :=
  (((code_emb A n).measurable.comp (e n).preserve.measurable).prodMk
    (code_emb A (n+1)).measurable).measurableEmbedding
      fun _ _ h => (code_emb A (n+1)).injective (congrArg Prod.snd h)

def encode (x : Path e) : Codes := fun n => code A n (atStage e n x)
theorem encode_emb : MeasurableEmbedding (encode e) := by
  refine (measurable_pi_lambda _ fun n =>
    (code_emb A n).measurable.comp (atStage_meas e n)).measurableEmbedding ?_
  intro x y h
  exact Subtype.ext (funext fun n => (code_emb A n).injective (congrFun h n))

theorem compatible {z : Codes} (h : ∀ n, window n z ∈ Set.range (step e n)) :
    z ∈ Set.range (encode e) := by
  choose y hy using h
  have left (n) : code A n ((e n).map (y n)) = z n := congrArg Prod.fst (hy n)
  have right (n) : code A (n+1) (y n) = z (n+1) := congrArg Prod.snd (hy n)
  let x : ∀ n, (A n).X := fun n => (e n).map (y n)
  have hx (n) : x (n+1) = y n :=
    (code_emb A (n+1)).injective ((left (n+1)).trans (right n).symm)
  exact ⟨⟨x,fun n => congrArg (e n).map (hx n)⟩, funext left⟩

/-- The law obtained by drawing one terminal point and projecting backwards
is already correct on every adjacent pair before the endpoint. -/
theorem finite_codes (n : ℕ) :
    ∃ f : (A n).X → Codes, Measurable f ∧ (∀ x, f x n = code A n x) ∧
      ∀ j < n, ((A n).μ.map f).map (window j) = (A (j+1)).μ.map (step e j) := by
  induction n with
  | zero =>
    exact ⟨fun x _ => code A 0 x, measurable_pi_lambda _ fun _ => (code_emb A 0).measurable,
      fun _ => rfl, fun _ hj => (Nat.not_lt_zero _ hj).elim⟩
  | succ n ih =>
    obtain ⟨f,hf,hend,hj⟩ := ih
    let g : (A (n+1)).X → Codes := fun x k =>
      if k ≤ n then f ((e n).map x) k else code A (n+1) x
    have hg : Measurable g := by
      refine measurable_pi_lambda _ fun k => ?_
      by_cases hk : k ≤ n
      · simp only [g,if_pos hk]
        exact ((measurable_pi_apply k).comp hf).comp (e n).preserve.measurable
      · simp only [g,if_neg hk]
        exact (code_emb A (n+1)).measurable
    refine ⟨g,hg,fun x => by simp [g],?_⟩
    intro j h
    rw [Measure.map_map (window_cont j).measurable hg]
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ h) with hjn | rfl
    · have heq : window j ∘ g = (window j ∘ f) ∘ (e n).map := by
        ext x <;> simp [g,window,hjn.le,Nat.succ_le_of_lt hjn]
      rw [heq,← Measure.map_map ((window_cont j).measurable.comp hf)
        (e n).preserve.measurable,(e n).preserve.map_eq,
        ← Measure.map_map (window_cont j).measurable hf,hj j hjn]
    · have heq : window j ∘ g = step e j := by
        funext x
        simp [g,window,step,hend]
      rw [heq]

/-- Recover a measure on genuine paths from its coded adjacent distributions. -/
theorem decode {ν : Measure Codes} [IsProbabilityMeasure ν]
    (h : ∀ n, ν.map (window n) = (A (n+1)).μ.map (step e n)) :
    ∃ μ : Measure (Path e), IsProbabilityMeasure μ ∧
      ∀ n, MeasurePreserving (atStage e n) μ (A n).μ := by
  have hs : ∀ᵐ z ∂ν, z ∈ Set.range (encode e) := by
    have hall : ∀ᵐ z ∂ν, ∀ n, window n z ∈ Set.range (step e n) := by
      apply ae_all_iff.mpr
      intro n
      have hr := (step_emb e n).measurableSet_range
      apply (ae_map_iff (p := fun u => u ∈ Set.range (step e n))
        (window_cont n).measurable.aemeasurable hr).mp
      rw [h n]
      exact ae_map_mem_range _ hr _
    exact hall.mono fun _ hz => compatible e hz
  let μ := ν.comap (encode e)
  have he : μ.map (encode e) = ν := by
    unfold μ
    rw [(encode_emb e).map_comap,Measure.restrict_eq_self_of_ae_mem hs]
  refine ⟨μ,(encode_emb e).isProbabilityMeasure_comap hs,fun n => ⟨atStage_meas e n,?_⟩⟩
  have pair := h n
  have w : ν.map (window n) = μ.map (window n ∘ encode e) := by
    rw [← he,Measure.map_map (window_cont n).measurable (encode_emb e).measurable]
  have marg := congrArg (Measure.map Prod.fst) (w.symm.trans pair)
  rw [Measure.map_map measurable_fst ((window_cont n).measurable.comp (encode_emb e).measurable),
    Measure.map_map measurable_fst (step_emb e n).measurable] at marg
  change μ.map (code A n ∘ atStage e n) =
    (A (n+1)).μ.map (code A n ∘ (e n).map) at marg
  rw [← Measure.map_map (code_emb A n).measurable (atStage_meas e n),
    ← Measure.map_map (code_emb A n).measurable (e n).preserve.measurable,
    (e n).preserve.map_eq] at marg
  exact ((code_emb A n).comap_map _).symm.trans
    ((congrArg (Measure.comap (code A n)) marg).trans ((code_emb A n).comap_map _))

/-- The limit conditioning field is the join of all prior conditioning fields. -/
def joined : MeasurableSpace (Path e) :=
  ⨆ n, (A n).H.comap (atStage e n)

omit [∀ n, StandardBorelSpace (A n).X] in
theorem joined_le : joined e ≤ inferInstanceAs (MeasurableSpace (Path e)) :=
  iSup_le fun n => (comap_mono (A n).sub).trans (atStage_meas e n).comap_le

variable (μ : Measure (Path e)) [IsProbabilityMeasure μ]
  (h : ∀ n, MeasurePreserving (atStage e n) μ (A n).μ)

def limit : Level where
  X := Path e
  μ := μ
  H := joined e
  sub := joined_le e

def leg (n : ℕ) : Link (A n) (limit e μ) where
  map := atStage e n
  preserve := h n
  field := measurable_iff_comap_le.mpr (le_iSup (fun j => (A j).H.comap (atStage e j)) n)

omit [∀ n, StandardBorelSpace (A n).X] in
theorem commutes (n : ℕ) (x : (limit e μ).X) :
    (e n).map ((leg e μ h (n+1)).map x) = (leg e μ h n).map x :=
  x.property n

omit [∀ n, StandardBorelSpace (A n).X] in
theorem generated :
    (limit e μ).m = generateFrom (cylinders (leg e μ h)) := by
  refine le_antisymm ?_ (generateFrom_le ?_)
  · change MeasurableSpace.comap (Subtype.val : Path e → ∀ n, (A n).X)
      MeasurableSpace.pi ≤ generateFrom (cylinders (leg e μ h))
    rw [MeasurableSpace.pi,MeasurableSpace.comap_iSup]
    apply iSup_le
    intro n
    rw [MeasurableSpace.comap_comp]
    rintro _ ⟨t,ht,rfl⟩
    exact measurableSet_generateFrom (s := cylinders (leg e μ h)) ⟨n,t,ht,rfl⟩
  · rintro _ ⟨n,t,ht,rfl⟩
    exact (h n).measurable ht

omit [∀ n, StandardBorelSpace (A n).X] in
theorem dense :
    Dense {x : Space (limit e μ) | ∃ n y, (leg e μ h n).pull y = x} :=
  dense_cylinders e (leg e μ h) (commutes e μ h) (generated e μ h)


/-- Existence of the compatible measure needs neither continuity nor
surjectivity of the factor maps. -/
theorem exists_law :
    ∃ η : Measure (Path e), IsProbabilityMeasure η ∧
      ∀ n, MeasurePreserving (atStage e n) η (A n).μ := by
  choose f hf _hterm hpair using finite_codes e
  let ρ (n : ℕ) := (A n).μ.map (f n)
  haveI hp (n) : IsProbabilityMeasure (ρ n) :=
    isProbabilityMeasure_map (hf n).aemeasurable
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have hu : (u : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨ν,hfin,hlim⟩ := weak_limit_real ρ (fun _ => by simp) u
  have hw (j) : ν.map (window j) = (A (j+1)).μ.map (step e j) := by
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro F
    rw [integral_map (window_cont j).measurable.aemeasurable F.continuous.aestronglyMeasurable]
    apply tendsto_nhds_unique (hlim (F ∘ window j) (F.continuous.comp (window_cont j)))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hu (eventually_gt_atTop j)] with n hn
    rw [← hpair n j hn,
      integral_map (window_cont j).measurable.aemeasurable F.continuous.aestronglyMeasurable]
    rfl
  haveI hν : IsProbabilityMeasure ν := by
    constructor
    change ν ((window 0) ⁻¹' Set.univ) = 1
    rw [← Measure.map_apply (window_cont 0).measurable
      MeasurableSet.univ, hw 0, Measure.map_apply (step_emb e 0).measurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]
  exact decode e hw

include h in
omit [∀ n, StandardBorelSpace (A n).X] in
theorem law_unique (ν : Measure (Path e))
    (g : ∀ n, MeasurePreserving (atStage e n) ν (A n).μ) : μ = ν := by
  have ca := cylinder_algebra e (leg e μ h) (commutes e μ h)
  refine Measure.ext_of_generateFrom_of_iUnion (cylinders (leg e μ h))
    (fun _ => Set.univ) (generated e μ h)
    (fun _ hs _ ht _ => ca.inter_mem hs ht) (Set.iUnion_const _)
    (fun _ => ca.univ_mem) (fun _ => measure_ne_top _ _) ?_
  rintro _ ⟨n,t,ht,rfl⟩
  change μ (atStage e n ⁻¹' t) = ν (atStage e n ⁻¹' t)
  rw [← Measure.map_apply (atStage_meas e n) ht,
    ← Measure.map_apply (μ := ν) (atStage_meas e n) ht,(h n).map_eq,(g n).map_eq]

/-- Compatible standard Borel inverse limit with a generated ambient space,
a joined conditioning field and dense pullbacks. -/
theorem standard_limit :
    ∃ (B : Level) (legs : ∀ n, Link (A n) B),
      StandardBorelSpace B.X ∧
      (∀ n x, (e n).map ((legs (n+1)).map x) = (legs n).map x) ∧
      B.m = generateFrom (cylinders legs) ∧
      B.H = (⨆ n, (A n).H.comap (legs n).map) ∧
      Dense {x : Space B | ∃ n y, (legs n).pull y = x} := by
  obtain ⟨η,p,k⟩ := exists_law e
  exact ⟨limit e η,leg e η k,path_std e,commutes e η k,generated e η k,rfl,dense e η k⟩

end Dynamics.JointRotation.Join.Saturation.Inverse
end
end

-- Source module Dynamics.AdvanceExtensionDiagram
section
/-! Simultaneous saturation for a diagram of standard Borel levels.
The objects have specified factor maps (faces, coordinate maps or actions),
one field per node and an observation in a fixed space per node. Isomorphic
nodes can carry different fields on the same full level. Equations between
composable maps, conditional laws of finite sets of planes, and prescribed
regressions on the fixed coordinates are allowed. -/

open MeasureTheory Filter Topology Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Saturation.Inverse

/-- A diagram records which requirements are imposed. All factor maps
preserve integrated probability laws. The selected product tests are
conditioned on the field of their source node. -/
structure Scheme where
  ground : ℕ → Level
  edge : ℕ → ℕ → Type
  id : ∀ i, edge i i
  comp : ∀ {i j k}, edge i j → edge j k → edge i k
  fieldMap : ∀ {i j}, edge i j → Prop
  boxes : ∀ (i d : ℕ) (j : Fin d → ℕ), (∀ a, edge i (j a)) → Prop
  joins : ∀ (i : ℕ) (_ : Bool) (d : ℕ) (j : Fin d → ℕ), (∀ a, edge i (j a)) →
    (Fin d → Bool) → Prop
  fixed : ∀ i, ((ground i).X → ℝ) → ((ground i).X → ℝ) → Prop

namespace Scheme
variable (S : Scheme)

/-- Fields in a prescribed join may be whole levels or their conditioning
fields. In particular one can prescribe the outside field and its join
with the parameter field, or specify that coordinates generate the full level. -/
def select (X : Level) (b : Bool) := if b then X.m else X.H

structure Model where
  L : ℕ → Level
  [std : ∀ i, StandardBorelSpace (L i).X]
  observe : ∀ i, (L i).X → (S.ground i).X
  original : ∀ i, MeasurePreserving (observe i) (L i).μ (S.ground i).μ
  face : ∀ {i j}, S.edge i j → (L i).X → (L j).X
  preserve : ∀ {i j} (f : S.edge i j), MeasurePreserving (face f) (L i).μ (L j).μ
  refl : ∀ i x, face (S.id i) x = x
  compose : ∀ {i j k} (f : S.edge i j) (g : S.edge j k) x,
    face (S.comp f g) x = face g (face f x)
  respects : ∀ {i j} (f : S.edge i j), S.fieldMap f → Measurable[(L i).H,(L j).H] (face f)
  boxes_meas : ∀ i d j fs, S.boxes i d j fs → ∀ a, Measurable[(L i).H,(L (j a)).H] (face (fs a))
  product : ∀ i d j fs, S.boxes i d j fs →
    ProductLaw (L i).μ (L i).H
      (fun a => (L (j a)).m.comap (face (fs a)))
      (fun a => (L (j a)).H.comap (face (fs a)))
  generates : ∀ i b d j fs bs, S.joins i b d j fs bs →
    select (L i) b = ⨆ a, (select (L (j a)) (bs a)).comap (face (fs a))
  reg : ∀ i F K, S.fixed i F K → Integrable F (S.ground i).μ →
    (L i).μ[F ∘ observe i | (L i).H] =ᵐ[(L i).μ] K ∘ observe i

attribute [instance] Model.std
variable {S}

structure Arrow (A B : S.Model) where
  proj : ∀ i, Link (A.L i) (B.L i)
  obs : ∀ i x, A.observe i ((proj i).map x) = B.observe i x
  commute : ∀ {i j} (f : S.edge i j) x, A.face f ((proj i).map x) = (proj j).map (B.face f x)

def identity (A : S.Model) : Arrow A A where
  proj := fun _ => ⟨_root_.id,MeasurePreserving.id _,measurable_id⟩
  obs := fun _ _ => rfl
  commute := fun _ _ => rfl

def compose {A B C : S.Model} (e : Arrow A B) (f : Arrow B C) : Arrow A C where
  proj i := ⟨(e.proj i).map ∘ (f.proj i).map,
    (e.proj i).preserve.comp (f.proj i).preserve,(e.proj i).field.comp (f.proj i).field⟩
  obs i x := (e.obs i _).trans (f.obs i x)
  commute g x := (e.commute g _).trans (congrArg (e.proj _).map (f.commute g x))

variable (S) in
def family : Family where
  Obj := S.Model
  level := Model.L
  Arrow := Arrow
  link := Arrow.proj
  id := identity
  comp := compose
  composite e f k x := (Link.compose (e.proj k) (f.proj k)
    (g := (compose e f).proj k) (fun _ => rfl) x).symm
  test a k := (countable_tests (a.L k)).choose
  dense a k := (countable_tests (a.L k)).choose_spec

namespace Tower
variable {A : ℕ → S.Model} (e : ∀ n, Arrow (A n) (A (n+1)))

abbrev chain (i : ℕ) (n : ℕ) : Link ((A n).L i) ((A (n+1)).L i) := (e n).proj i
abbrev Point (i) := Path (chain e i)
abbrev get (i n : ℕ) := atStage (chain e i) n
def law (i : ℕ) : Measure (Point e i) := (exists_law (chain e i)).choose
instance prob (i : ℕ) : IsProbabilityMeasure (law e i) :=
  (exists_law (chain e i)).choose_spec.1
theorem get_pres (i n : ℕ) : MeasurePreserving (get e i n) (law e i) ((A n).L i).μ :=
  (exists_law (chain e i)).choose_spec.2 n

def view (i : ℕ) : Point e i → (S.ground i).X := (A 0).observe i ∘ get e i 0
theorem view_eq (i n : ℕ) : (A n).observe i ∘ get e i n = view e i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext x
    rw [← ih]
    change (A (n+1)).observe i (x.val (n+1)) = (A n).observe i (x.val n)
    exact ((e n).obs i _).symm.trans (congrArg ((A n).observe i) (x.property n))

variable {i j k : ℕ}

def face (f : S.edge i j) (x : Point e i) : Point e j :=
  ⟨fun n => (A n).face f (x.val n),fun n =>
    ((e n).commute f _).symm.trans (congrArg ((A n).face f) (x.property n))⟩

theorem face_pres (f : S.edge i j) :
    MeasurePreserving (face e f) (law e i) (law e j) := by
  have hm : Measurable (face e f) :=
    (measurable_pi_lambda (fun x : Point e i => fun n => (A n).face f (x.val n))
      fun n => ((A n).preserve f).measurable.comp (get_pres e i n).measurable).subtype_mk
  refine ⟨hm,(law_unique (chain e j) (law e j) (get_pres e j) _ ?_).symm⟩
  intro n
  refine ⟨(get_pres e j n).measurable,?_⟩
  rw [Measure.map_map (get_pres e j n).measurable hm]
  exact (((A n).preserve f).comp (get_pres e i n)).map_eq

def ambient (i) := limit (chain e i) (law e i)
theorem ambient_full (i) :
    (ambient e i).m = ⨆ n, ((A n).L i).m.comap (get e i n) := by
  change MeasurableSpace.comap (Subtype.val : Point e i → ∀ n, ((A n).L i).X)
    MeasurableSpace.pi = _
  simp only [MeasurableSpace.pi,MeasurableSpace.comap_iSup,MeasurableSpace.comap_comp]
  rfl

/-- The field of each stage on the compatible path space is increasing. -/
def fields (i : ℕ) : Filtration ℕ (ambient e i).m where
  seq n := ((A n).L i).H.comap (get e i n)
  mono' := by
    apply monotone_nat_of_le_succ
    intro n
    have x := MeasurableSpace.comap_mono (g := get e i (n+1)) ((e n).proj i).field.comap_le
    rw [MeasurableSpace.comap_comp,
      show ((e n).proj i).map ∘ get e i (n+1) = get e i n from funext fun z => z.property n] at x
    exact x
  le' n := (MeasurableSpace.comap_mono ((A n).L i).sub).trans (get_pres e i n).measurable.comap_le

theorem face_meas (f : S.edge i j)
    (h : ∀ n, Measurable[((A n).L i).H,((A n).L j).H] ((A n).face f)) :
    Measurable[(ambient e i).H,(ambient e j).H] (face e f) := by
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap (face e f) (⨆ n, (fields e j) n) ≤ ⨆ n, (fields e i) n
  rw [MeasurableSpace.comap_iSup]
  apply iSup_mono
  intro n
  change MeasurableSpace.comap (face e f) (((A n).L j).H.comap (get e j n)) ≤ _
  rw [MeasurableSpace.comap_comp]
  have h' := MeasurableSpace.comap_mono (g := get e i n) (h n).comap_le
  rw [MeasurableSpace.comap_comp] at h'
  exact h'

/-- Conditioning by the parameter of a lower face. -/
def parameters (f : S.edge i j) : Filtration ℕ (ambient e i).m where
  seq n := ((fields e j) n).comap (face e f)
  mono' := fun _ _ h => MeasurableSpace.comap_mono ((fields e j).mono h)
  le' n := (MeasurableSpace.comap_mono ((fields e j).le n)).trans
    (face_pres e f).measurable.comap_le

/-- Conditioning by a complete lower face, including all its labels. -/
def planes (f : S.edge i j) : Filtration ℕ (ambient e i).m where
  seq n := (((A n).L j).m.comap (get e j n)).comap (face e f)
  mono' := by
    apply monotone_nat_of_le_succ
    intro n
    apply MeasurableSpace.comap_mono
    have x := MeasurableSpace.comap_mono (g := get e j (n+1))
      ((e n).proj j).preserve.measurable.comap_le
    rw [MeasurableSpace.comap_comp,
      show ((e n).proj j).map ∘ get e j (n+1) = get e j n from funext fun z => z.property n] at x
    exact x
  le' n := (MeasurableSpace.comap_mono (get_pres e j n).measurable.comap_le).trans
    (face_pres e f).measurable.comap_le

theorem boxes_hold (i d j fs) (h : S.boxes i d j fs) :
    ProductLaw (law e i) (ambient e i).H
      (fun a => (ambient e (j a)).m.comap (face e (fs a)))
      (fun a => (ambient e (j a)).H.comap (face e (fs a))) := by
  have pl (a) : (ambient e (j a)).m.comap (face e (fs a)) = ⨆ n, planes e (fs a) n := by
    rw [ambient_full,MeasurableSpace.comap_iSup]
    rfl
  have pq (a) : (ambient e (j a)).H.comap (face e (fs a)) = ⨆ n, parameters e (fs a) n := by
    change MeasurableSpace.comap _ (⨆ n, fields e (j a) n) = _
    rw [MeasurableSpace.comap_iSup]
    rfl
  simp only [pl,pq]
  haveI : @IsFiniteMeasure (ambient e i).X (ambient e i).m (law e i) :=
    inferInstanceAs (IsFiniteMeasure (law e i))
  refine ProductLaw.limit (fields e i) (fun a => planes e (fs a))
    (fun a => parameters e (fs a))
    (fun a n => MeasurableSpace.comap_mono
      (MeasurableSpace.comap_mono ((A n).L (j a)).sub)) ?_ ?_
  · intro a n
    change MeasurableSpace.comap (face e (fs a))
      (((A n).L (j a)).H.comap (get e (j a) n)) ≤ _
    rw [MeasurableSpace.comap_comp]
    have h' := MeasurableSpace.comap_mono (g := get e i n)
      ((A n).boxes_meas i d j fs h a).comap_le
    rw [MeasurableSpace.comap_comp] at h'
    exact h'
  · intro n
    have hp := ProductLaw.pull (B := (A n).L i) (get_pres e i n) ((A n).L i).sub
      (fun a => ((A n).preserve (fs a)).measurable.comap_le)
      (fun a => (MeasurableSpace.comap_mono ((A n).L (j a)).sub).trans
        ((A n).preserve (fs a)).measurable.comap_le) ((A n).product i d j fs h)
    simp only [MeasurableSpace.comap_comp] at hp
    change ProductLaw _ _
      (fun a => (((A n).L (j a)).m.comap (get e (j a) n)).comap (face e (fs a)))
      (fun a => (((A n).L (j a)).H.comap (get e (j a) n)).comap (face e (fs a)))
    simp only [MeasurableSpace.comap_comp]
    exact hp

theorem select_eq (i b) :
    select (ambient e i) b =
      ⨆ n, (select ((A n).L i) b).comap (get e i n) := by
  cases b
  · rfl
  · exact ambient_full e i

theorem generates_hold (i b d j fs bs) (h : S.joins i b d j fs bs) :
    select (ambient e i) b =
      ⨆ a, (select (ambient e (j a)) (bs a)).comap (face e (fs a)) := by
  rw [select_eq]
  have h' (n : ℕ) := (A n).generates i b d j fs bs h
  simp only [h',select_eq,MeasurableSpace.comap_iSup,MeasurableSpace.comap_comp]
  rw [iSup_comm]
  rfl

theorem fixed_hold (i F K) (h : S.fixed i F K) (hi : Integrable F (S.ground i).μ) :
    (law e i)[F ∘ view e i|(ambient e i).H] =ᵐ[law e i] K ∘ view e i := by
  haveI : @IsFiniteMeasure (ambient e i).X (ambient e i).m (law e i) :=
    inferInstanceAs (IsFiniteMeasure (law e i))
  apply regression_limit (fields e i)
  intro n
  rw [← view_eq e i n]
  have it : Integrable (F ∘ (A n).observe i) ((A n).L i).μ :=
    (((A n).original i).integrable_comp hi.aestronglyMeasurable).mpr hi
  exact (transfer_ce (B := (A n).L i) (get_pres e i n) ((A n).L i).sub it).trans
    ((get_pres e i n).quasiMeasurePreserving.ae_eq ((A n).reg i F K h hi))

def apex : S.Model where
  L := ambient e
  std i := path_std (chain e i)
  observe := view e
  original i := ((A 0).original i).comp (get_pres e i 0)
  face := face e
  preserve := face_pres e
  refl i x := Subtype.ext (funext fun n => (A n).refl i (x.val n))
  compose f g x := Subtype.ext (funext fun n => (A n).compose f g (x.val n))
  respects f h := face_meas e f (fun n => (A n).respects f h)
  boxes_meas i d j fs h a := face_meas e (fs a) (fun n => (A n).boxes_meas i d j fs h a)
  product := boxes_hold e
  generates := generates_hold e
  reg := fixed_hold e

def project (n) : Arrow (A n) (apex e) where
  proj i := leg (chain e i) (law e i) (get_pres e i) n
  obs i x := congrFun (view_eq e i n) x
  commute _ _ := rfl

end Tower

/-- The inverse limit belongs to the same diagram class, without an
abstract existence or closure hypothesis. -/
theorem limits (S : Scheme) : S.family.Limits := by
  intro A e
  change ℕ → S.Model at A
  change ∀ n, Arrow (A n) (A (n+1)) at e
  exact ⟨Tower.apex e,Tower.project e,
    fun n _ x => x.property n,fun i =>
      generated (Tower.chain e i) (Tower.law e i) (Tower.get_pres e i)⟩

/-- Simultaneous projection stability for every subsequent diagram extension.
All fixed-coordinate and plane requirements hold on the new diagram itself. -/
theorem saturated (A : S.Model) :
    ∃ B : S.Model, Nonempty (Arrow A B) ∧ S.family.Saturated B :=
  Family.simultaneous S.family S.limits.closed A

theorem saturated_conditional (A : S.Model) :
    ∃ B : S.Model, Nonempty (Arrow A B) ∧
      ∀ {C : S.Model} (f : Arrow B C) (i : ℕ) (g : (B.L i).X → ℂ),
      MemLp g 2 (B.L i).μ →
      (C.L i).μ[g ∘ (f.proj i).map | (C.L i).H] =ᵐ[(C.L i).μ]
        ((B.L i).μ[g|(B.L i).H]) ∘ (f.proj i).map :=
  Family.simultaneous_conditional S.limits A

end Scheme
end Dynamics.JointRotation.Join.Saturation.Inverse
end
end

-- Source module Dynamics.AdvanceExtensionSquare
section
/-! Passage from (10) to (11) on a common realization of a roll.
The full row is the old level, the old outside field is read from
the shared states, and the enlarged outside field belongs to the new
level. The row need not determine the enlarged field. -/

open MeasureTheory ProbabilityTheory Filter
open Dynamics.JointRotation.Plane.Shared
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Saturation.Inverse.Scheme

variable {S : Scheme} {A B : S.Model} {Ω : Type} [m : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Every realized projection out of a saturated diagram satisfies the
event identity needed to lift the shared-state law to the whole row. -/
theorem stable (sat : S.family.Saturated A) (f : Arrow A B) (i : ℕ)
    {z : Ω → (B.L i).X} (hz : MeasurePreserving z μ (B.L i).μ) :
    Stable μ ((A.L i).m.comap ((f.proj i).map ∘ z))
      ((B.L i).H.comap z) ((A.L i).H.comap ((f.proj i).map ∘ z)) := by
  rintro _ ⟨s,hs,rfl⟩
  let g := s.indicator (fun _ => (1:ℝ))
  have hg : MemLp g 2 (A.L i).μ := (memLp_const _).indicator hs
  have he : (((f.proj i).map ∘ z) ⁻¹' s).indicator (fun _ => (1:ℝ)) =
      g ∘ (f.proj i).map ∘ z := by
    funext x
    simp only [g,Set.indicator,Function.comp_apply,Set.mem_preimage]
  rw [he]
  exact (Family.Saturated.promote (D := S.family) (b := A) (c := B) sat f i hg hz).trans
    (realize (B := A.L i) ((f.proj i).preserve.comp hz) (hg.integrable (by norm_num))).symm

/-- Simultaneous stability of all realized roll projections from one chosen
extension. The chosen extension may depend on the initial diagram only. -/
theorem has_stable (X : S.Model) :
    ∃ A : S.Model, Nonempty (Arrow X A) ∧
      ∀ {B : S.Model} (f : Arrow A B) (i : ℕ)
        {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (z : Ω → (B.L i).X), MeasurePreserving z μ (B.L i).μ →
        Stable μ ((A.L i).m.comap ((f.proj i).map ∘ z))
          ((B.L i).H.comap z) ((A.L i).H.comap ((f.proj i).map ∘ z)) := by
  obtain ⟨Y,u,hY⟩ := saturated X
  refine ⟨Y,u,?_⟩
  intro C f i Ω m ν hν z hz
  exact stable hY f i hz

variable {J L Q U Y : Type} [Fintype J] [MeasurableSpace L] [MeasurableSpace Q]
  [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace.CountableOrCountablyGenerated L U]
  [Nonempty Q] [StandardBorelSpace Q]
  {ρ : Measure L} [IsProbabilityMeasure ρ]
  {π : Kernel L Q} [IsMarkovKernel π] {η : Kernel U Y} [IsMarkovKernel η]
  {ν : Measure U} [IsProbabilityMeasure ν] {e : Q → U} {r : Y → U}
  {y : Ω → J → Y} {v : Ω → L × (J → Q)}

/-- Equation (11) for a realized roll of the saturated diagram. The
conditioning identity is supplied by the saturation construction, given
an admissible extension arrow and the shared-state field identification. -/
theorem square (sat : S.family.Saturated A) (f : Arrow A B) (i : ℕ)
    {z : Ω → (B.L i).X} (hz : MeasurePreserving z μ (B.L i).μ)
    (shared : (A.L i).H.comap ((f.proj i).map ∘ z) = MeasurableSpace.comap y inferInstance)
    (hv : Measurable[(B.L i).H.comap z] v)
    (he : Measurable e) (hr : Measurable r)
    (readable : ∀ᵐ u ∂ν, ∀ᵐ w ∂η u, r w = u)
    (base : ∀ᵐ b ∂ρ, (π b).map e = ν) (cols : Columns μ ρ π η e y v) :
    Given μ ((A.L i).m.comap ((f.proj i).map ∘ z)) v
      (fun ω => r ∘ y ω) (draw ρ (atCell π e)) := by
  have hs := stable sat f i hz
  rw [shared] at hs
  have hy : Measurable[(A.L i).m.comap ((f.proj i).map ∘ z)] y :=
    Measurable.of_comap_le (shared.symm.le.trans (MeasurableSpace.comap_mono (A.L i).sub))
  exact parameter_identity ((f.proj i).preserve.comp hz).measurable.comap_le
    ((MeasurableSpace.comap_mono (B.L i).sub).trans hz.measurable.comap_le)
    hy hv hs he hr readable base cols

end Dynamics.JointRotation.Join.Saturation.Inverse.Scheme
end
end

-- Source module Dynamics.AdvanceExtensionRefine
section
/-! Separate conditioning of a product of planes, used in §4 for the
initial parameter fields and for the last step in the proof for rolls. -/
open MeasureTheory MeasurableSpace Filter
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Saturation.Inverse

variable {Ω I : Type}

/-- One event of the old conditioning field and one event per new slice. -/
def rect (P : MeasurableSpace Ω) (A : I → MeasurableSpace Ω) : Set (Set Ω) :=
  {u | ∃ (s : Set Ω) (t : I → Set Ω), MeasurableSet[P] s ∧
    (∀ i, MeasurableSet[A i] (t i)) ∧ s ∩ (⋂ i, t i) = u}

variable (P : MeasurableSpace Ω) (A : I → MeasurableSpace Ω)
theorem rect_pi : IsPiSystem (rect P A) := by
  rintro _ ⟨s,t,hs,ht,rfl⟩ _ ⟨w,v,hw,hv,rfl⟩ _
  refine ⟨s ∩ w,fun i => t i ∩ v i,hs.inter hw,fun i => (ht i).inter (hv i),?_⟩
  rw [Set.iInter_inter_distrib]
  exact Set.inter_inter_inter_comm _ _ _ _

theorem rect_univ : Set.univ ∈ rect P A :=
  ⟨Set.univ,fun _ => Set.univ,MeasurableSet.univ,fun _ => MeasurableSet.univ,by simp⟩

variable [Fintype I]
theorem rect_gen : P ⊔ (⨆ i, A i) = generateFrom (rect P A) := by
  refine le_antisymm (sup_le ?_ (iSup_le ?_)) (generateFrom_le ?_)
  · intro s hs
    exact measurableSet_generateFrom (s := rect P A)
      ⟨s,fun _ => Set.univ,hs,fun _ => MeasurableSet.univ,by simp⟩
  · intro j s hs
    let t (i : I) := if i = j then s else Set.univ
    have ht (i : I) : MeasurableSet[A i] (t i) := by
      by_cases hij : i = j
      · subst i
        simpa [t] using hs
      · simp [t,hij]
    refine measurableSet_generateFrom (s := rect P A)
      ⟨Set.univ,t,MeasurableSet.univ,ht,?_⟩
    ext x
    simp only [Set.univ_inter,Set.mem_iInter]
    refine ⟨fun h => by simpa [t] using h j,?_⟩
    intro hx i
    by_cases hij : i = j <;> simp [t,hij,hx]
  · rintro _ ⟨s,t,hs,ht,rfl⟩
    have hsub (i) : A i ≤ P ⊔ ⨆ i, A i := (le_iSup A i).trans le_sup_right
    exact MeasurableSet.inter ((show P ≤ P ⊔ ⨆ i, A i from le_sup_left) _ hs)
      (MeasurableSet.iInter fun i => hsub i _ (ht i))

variable {P A}
variable {R Q : I → MeasurableSpace Ω}
variable {m : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]

theorem integrable_prod_bounded {F : I → Ω → ℝ} (hm : ∀ i, StronglyMeasurable[m] (F i))
    (hb : ∀ i, ∃ C : ℝ, ∀ᵐ x ∂μ, ‖F i x‖ ≤ C) : Integrable (∏ i, F i) μ := by
  choose C hc using hb
  refine (integrable_const (∏ i, C i)).mono'
    (Finset.stronglyMeasurable_prod' _ (fun i _ => hm i)).aestronglyMeasurable ?_
  filter_upwards [ae_all_iff.mpr hc] with x hx
  rw [Finset.prod_apply,norm_prod]
  exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => hx i)

/-- The two product tests agree after integration against an arbitrary
box of conditioning events. -/
theorem ProductLaw.on_rect (law : ProductLaw μ P R Q)
    (hp : P ≤ m) (hr : ∀ i, R i ≤ m) (qa : ∀ i, Q i ≤ A i) (ar : ∀ i, A i ≤ R i)
    {F : I → Ω → ℝ} (hm : ∀ i, StronglyMeasurable[R i] (F i))
    (hb : ∀ i, ∃ C : ℝ, ∀ᵐ x ∂μ, ‖F i x‖ ≤ C)
    {u : Set Ω} (hu : u ∈ rect P A) :
    (∫ x in u, (∏ i, μ[F i|A i]) x ∂μ) = ∫ x in u, (∏ i, F i) x ∂μ := by
  obtain ⟨s,t,hs,ht,rfl⟩ := hu
  have ha (i) := (ar i).trans (hr i)
  have ht' : MeasurableSet[m] (⋂ i, t i) := MeasurableSet.iInter fun i => ha i _ (ht i)
  choose C hc using hb
  have hi (i) : Integrable (F i) μ := (integrable_const (C i)).mono'
    ((hm i).mono (hr i)).aestronglyMeasurable (hc i)
  have box (G : I → Ω → ℝ) (mg : ∀ i, StronglyMeasurable[R i] (G i))
      (bg : ∀ i, ∀ᵐ x ∂μ, ‖G i x‖ ≤ C i) :
      (∫ x in s ∩ ⋂ i, t i, (∏ i, G i) x ∂μ) =
        ∫ x in s, (∏ i, μ[(t i).indicator (G i)|Q i]) x ∂μ := by
    let T := fun i => (t i).indicator (G i)
    have mt (i) : StronglyMeasurable[R i] (T i) := (mg i).indicator (ar i _ (ht i))
    have bt (i) : ∃ c : ℝ, ∀ᵐ x ∂μ, ‖T i x‖ ≤ c :=
      ⟨C i,(bg i).mono fun x hx => (norm_indicator_le_norm_self (G i) x).trans hx⟩
    have it := integrable_prod_bounded (fun i => (mt i).mono (hr i)) bt
    have eq : ∏ i, T i = (⋂ i, t i).indicator (∏ i, G i) := by
      simpa using prod_indicator Finset.univ t G
    rw [← setIntegral_indicator ht',← eq,← setIntegral_condExp hp it hs]
    exact integral_congr_ae (ae_restrict_of_ae (law T mt bt))
  rw [box (fun i => μ[F i|A i]) (fun i => stronglyMeasurable_condExp.mono (ar i))
      (fun i => ce_bound (ha i) (hi i) (hc i)),box F hm hc]
  have each : ∀ᵐ x ∂μ, ∀ i, μ[(t i).indicator (μ[F i|A i])|Q i] x =
      μ[(t i).indicator (F i)|Q i] x := by
    refine ae_all_iff.mpr fun i =>
      (condExp_congr_ae (condExp_indicator (hi i) (ht i)).symm).trans
        (condExp_condExp_of_le (qa i) (ha i))
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae each] with x hx
  simp only [Finset.prod_apply,hx]


/-- Disintegrating a product law separately over the individual slices
preserves the product property. The new field A i is the old parameter
of plane i together with the information retained inside that plane. -/
theorem ProductLaw.refine_planes (law : ProductLaw μ P R Q)
    (hp : P ≤ m) (hr : ∀ i, R i ≤ m) (qa : ∀ i, Q i ≤ A i) (ar : ∀ i, A i ≤ R i) :
    ProductLaw μ (P ⊔ ⨆ i, A i) R A := by
  intro F hm hb
  have ha (i) := (ar i).trans (hr i)
  have hs : P ⊔ ⨆ i, A i ≤ m := sup_le hp (iSup_le ha)
  have hprod := integrable_prod_bounded (fun i => (hm i).mono (hr i)) hb
  choose C hc using hb
  have hi (i) : Integrable (F i) μ := (integrable_const (C i)).mono'
    ((hm i).mono (hr i)).aestronglyMeasurable (hc i)
  let G := ∏ i, μ[F i|A i]
  have hg : Integrable G μ := prod_ce_int _ ha hi hc
  have gm : StronglyMeasurable[P ⊔ ⨆ i, A i] G :=
    Finset.stronglyMeasurable_prod' _ fun i _ =>
      stronglyMeasurable_condExp.mono ((le_iSup A i).trans le_sup_right)
  have eq (u) (hu : u ∈ rect P A) :
      (∫ x in u, G x ∂μ) = ∫ x in u, (∏ i, F i) x ∂μ :=
    law.on_rect hp hr qa ar hm (fun i => ⟨C i,hc i⟩) hu
  have all : ∀ u, MeasurableSet[P ⊔ ⨆ i, A i] u →
      (∫ x in u, G x ∂μ) = ∫ x in u, (∏ i, F i) x ∂μ := by
    refine MeasurableSpace.induction_on_inter (C := fun u _ =>
      (∫ x in u, G x ∂μ) = ∫ x in u, (∏ i, F i) x ∂μ)
      (rect_gen P A) (rect_pi P A) (by simp) eq ?_ ?_
    · intro t ht ih
      have total := eq _ (rect_univ P A)
      rw [setIntegral_univ,setIntegral_univ] at total
      rw [setIntegral_compl (hs _ ht) hg,setIntegral_compl (hs _ ht) hprod,total,ih]
    · intro f hd hf ih
      rw [integral_iUnion (fun i => hs _ (hf i)) hd hg.integrableOn,
        integral_iUnion (fun i => hs _ (hf i)) hd hprod.integrableOn]
      exact tsum_congr ih
  exact (ae_eq_condExp_of_forall_setIntegral_eq hs hprod
    (fun _ _ _ => hg.integrableOn) (fun s h _ => all s h) gm.aestronglyMeasurable).symm

end Dynamics.JointRotation.Join.Saturation.Inverse
end
end

-- Source module Dynamics.JoinRoll
section
/-! The missing-slice induction in the roll argument in Section 4.
Tests are real-valued. In particular indicators give cylinder sets. -/

open MeasureTheory Filter Topology Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Roll

variable {Ω : Type} {m : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
   {P H Q : MeasurableSpace Ω}

def terms (F : ℕ → Ω → ℝ) (n : ℕ) : Ω → ℝ := ∏ i ∈ range n, F i

omit [MeasurableSpace Ω] in
theorem next (F : ℕ → Ω → ℝ) (n : ℕ) : terms F (n+1) = terms F n * F n :=
  prod_range_succ _ _

omit [MeasurableSpace Ω] in
theorem term_bound (F : ℕ → Ω → ℝ) (n : ℕ) (h : ∀ i < n, ∀ x, ‖F i x‖ ≤ 1)
    (x : Ω) : ‖terms F n x‖ ≤ 1 := by
  rw [terms,prod_apply,norm_prod]
  exact prod_le_one (fun _ _ => norm_nonneg _) (fun i hi => h i (mem_range.mp hi) _)

/-- Given the individual kernels under the enlarged fields, condition
backwards to get the full product under the original outside field P.
Each kernel is allowed to depend on the smaller information H. -/
theorem missing (hHP : H ≤ P) (hPm : P ≤ m)
    (F K : ℕ → Ω → ℝ) (T : ℕ → MeasurableSpace Ω) (n : ℕ)
    (tower : ∀ i < n, P ≤ T i ∧ T i ≤ m)
    (int : ∀ i < n, Integrable (F i) μ)
    (bd : ∀ i < n, ∀ x, ‖F i x‖ ≤ 1)
    (history : ∀ i < n, StronglyMeasurable[T i] (terms F i))
    (base : ∀ i < n, StronglyMeasurable[H] (K i))
    (step : ∀ i < n, μ[F i | T i] =ᵐ[μ] K i) :
    μ[terms F n | P] =ᵐ[μ] terms K n := by
  induction n with
  | zero =>
    have e (G : ℕ → Ω → ℝ) : terms G 0 = (fun _ => (1:ℝ)) := by ext; simp [terms]
    rw [e,e,condExp_of_stronglyMeasurable hPm stronglyMeasurable_const (integrable_const _)]
  | succ n ih =>
    have prev := ih (fun i h => tower i (Nat.lt_succ_of_lt h))
      (fun i h => int i (Nat.lt_succ_of_lt h)) (fun i h => bd i (Nat.lt_succ_of_lt h))
      (fun i h => history i (Nat.lt_succ_of_lt h)) (fun i h => base i (Nat.lt_succ_of_lt h))
      (fun i h => step i (Nat.lt_succ_of_lt h))
    have lt := Nat.lt_succ_self n
    have t := tower n lt
    have hF := history n lt
    have bnd := term_bound F n (fun i h => bd i (Nat.lt_succ_of_lt h))
    have ti : Integrable (terms F n) μ :=
      (integrable_const (1:ℝ)).mono' (hF.mono t.2).aestronglyMeasurable (ae_of_all μ bnd)
    have inner : μ[terms F (n+1) | T n] =ᵐ[μ] terms F n * K n := by
      rw [next]
      exact (condExp_stronglyMeasurable_mul_of_bound t.2 hF (int n lt) 1 (ae_of_all μ bnd)).trans
        (EventuallyEq.rfl.mul (step n lt))
    have both : Integrable (terms F n * K n) μ :=
      integrable_condExp.congr inner
    have pull := condExp_mul_of_stronglyMeasurable_right ((base n lt).mono hHP) both ti
    rw [next K]
    exact (condExp_condExp_of_le t.1 t.2).symm.trans
      ((condExp_congr_ae inner).trans (pull.trans (prev.mul EventuallyEq.rfl)))

end Dynamics.JointRotation.Join.Roll
end
end

-- Source module Dynamics.JoinExchange
section
/-! The outside-plane regression is unchanged after adjoining the missing
slices. Indicators suffice via the π-system theorem. -/
open MeasureTheory Filter Topology Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Roll
variable {Ω : Type} {P H Q : MeasurableSpace Ω} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

theorem exchange (hp : P ≤ m) (hq : Q ≤ m) (hh : H ≤ P) (hhq : H ≤ Q)
    {C : Set (Set Ω)} (gen : Q = MeasurableSpace.generateFrom C) (pi : IsPiSystem C)
    (miss : ∀ s ∈ C, ∃ K : Ω → ℝ, StronglyMeasurable[H] K ∧ (∀ x, ‖K x‖ ≤ 1) ∧
      μ[s.indicator (fun _ => (1:ℝ))|P] =ᵐ[μ] K)
    {F : Ω → ℝ} (meas : StronglyMeasurable[P] F) (int : Integrable F μ) :
    μ[F|Q] =ᵐ[μ] μ[F|H] := by
  have eqall : ∀ s, MeasurableSet[Q] s →
      (∫ x in s, (μ[F|H]) x ∂μ) = ∫ x in s, F x ∂μ := by
    refine MeasurableSpace.induction_on_inter (C := fun s _ =>
      (∫ x in s, (μ[F|H]) x ∂μ) = ∫ x in s, F x ∂μ) gen pi (by simp) ?_ ?_ ?_
    · intro s h
      have hs : MeasurableSet[m] s := hq s (gen.symm ▸ MeasurableSpace.measurableSet_generateFrom h)
      obtain ⟨K,hk,hb,ek⟩ := miss s h
      have eq (G : Ω → ℝ) (gm : StronglyMeasurable[P] G) (gi : Integrable G μ) :
          (∫ x, (K*G) x ∂μ) = ∫ x in s, G x ∂μ := by
        let A := s.indicator (fun _ => (1:ℝ))
        have e : A*G = s.indicator G := by funext x; by_cases h : x ∈ s <;> simp [A,h]
        have ha : Integrable A μ := (integrable_const (1:ℝ)).indicator hs
        have hprod := condExp_mul_of_stronglyMeasurable_right gm
          (show Integrable (A*G) μ by rw [e]; exact gi.indicator hs) ha
        have v : μ[A*G|P] =ᵐ[μ] K * G := hprod.trans (ek.mul EventuallyEq.rfl)
        rw [e] at v
        rw [← integral_congr_ae v, integral_condExp hp, integral_indicator hs]
      have w := condExp_stronglyMeasurable_mul_of_bound (hh.trans hp) hk int 1 (ae_of_all μ hb)
      rw [← eq _ (stronglyMeasurable_condExp.mono hh) integrable_condExp, ← eq _ meas int,
        ← integral_congr_ae w, integral_condExp (hh.trans hp)]
    · intro t ht ih
      rw [setIntegral_compl (hq _ ht) integrable_condExp, setIntegral_compl (hq _ ht) int,
        integral_condExp (hh.trans hp), ih]
    · intro f hd hf ih
      rw [integral_iUnion (fun i => hq _ (hf i)) hd integrable_condExp.integrableOn,
        integral_iUnion (fun i => hq _ (hf i)) hd int.integrableOn]
      exact tsum_congr ih
  exact (ae_eq_condExp_of_forall_setIntegral_eq hq int (fun _ _ _ => integrable_condExp.integrableOn)
    (fun s hs _ => eqall s hs) (stronglyMeasurable_condExp.mono hhq).aestronglyMeasurable).symm


/-- Each generating event is a cylinder in the missing slices and the
known data. A test of the known data can be included as a trivial step. -/
def SliceTower (μ : @Measure Ω m) (P H : MeasurableSpace Ω) (s : Set Ω) : Prop :=
  ∃ (A K : ℕ → Ω → ℝ) (T : ℕ → MeasurableSpace Ω) (n : ℕ),
    s.indicator (fun _ => (1:ℝ)) = terms A n ∧
    (∀ i < n, P ≤ T i ∧ T i ≤ m) ∧
    (∀ i < n, Integrable (A i) μ) ∧
    (∀ i < n, ∀ x, ‖A i x‖ ≤ 1) ∧
    (∀ i < n, StronglyMeasurable[T i] (terms A i)) ∧
    (∀ i < n, StronglyMeasurable[H] (K i)) ∧
    (∀ i < n, ∀ x, ‖K i x‖ ≤ 1) ∧
    (∀ i < n, μ[A i | T i] =ᵐ[μ] K i)

/-- In roll notation, take P = σ(E,O), H = σ(E,A), Q = σ(E,A,B).
Every integrable test of the outside planes keeps the same conditional
expectation when the missing slices B are added to H. -/
theorem outside (hp : P ≤ m) (hq : Q ≤ m) (hh : H ≤ P) (hhq : H ≤ Q)
    {C : Set (Set Ω)} (gen : Q = MeasurableSpace.generateFrom C) (pi : IsPiSystem C)
    (towers : ∀ s ∈ C, SliceTower μ P H s)
    {F : Ω → ℝ} (meas : StronglyMeasurable[P] F) (int : Integrable F μ) :
    μ[F|Q] =ᵐ[μ] μ[F|H] := by
  refine exchange hp hq hh hhq gen pi ?_ meas int
  intro s hs
  obtain ⟨A,K,T,n,eq,tower,ia,ba,history,bk,bd,step⟩ := towers s hs
  rw [eq]
  exact ⟨terms K n, Finset.stronglyMeasurable_prod' _ (fun i hi => bk i (mem_range.mp hi)),
    term_bound K n bd, missing hh hp A K T n tower ia ba history bk step⟩

end Dynamics.JointRotation.Join.Roll
end
end

-- Source module Dynamics.AdvanceExtensionRoll
section
/-! The missing-plane step of §4. Adjoin one missing slice at a time.
A realized smaller roll provides stability for events of that slice.
At each step this suffices to leave the conditional law of every outside
test unchanged. No simultaneous family of missing-slice kernels is needed. -/

open MeasureTheory Filter Topology
open Dynamics.JointRotation.Plane.Shared
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Saturation.Inverse

variable {Ω I : Type}
variable {H O C K : MeasurableSpace Ω}
variable {R Q A : I → MeasurableSpace Ω}
variable [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Supply the bounded representatives used in the exchange argument.
Only events of C are tested by the smaller-roll identity. -/
theorem missing_rectangle (ho : O ≤ m) (hc : C ≤ m) (hh : H ≤ O) (hk : K ≤ H)
    (h : Stable μ C O K) {s t : Set Ω} (hs : MeasurableSet[H] s) (ht : MeasurableSet[C] t) :
    ∃ G : Ω → ℝ, StronglyMeasurable[H] G ∧ (∀ x, ‖G x‖ ≤ 1) ∧
      μ[(s ∩ t).indicator (fun _ => (1:ℝ))|O] =ᵐ[μ] G := by
  let F := t.indicator (fun _ => (1:ℝ))
  let v := μ[F|K]
  let G := fun x => max (-1) (min 1 (v x))
  have vm : Measurable[H] v := (stronglyMeasurable_condExp.mono hk).measurable
  have gm : Measurable[H] G := measurable_const.max (measurable_const.min vm)
  have gb (x) : ‖G x‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_le]
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have fi : Integrable F μ := (integrable_const _).indicator (hc _ ht)
  have fb : ∀ᵐ x ∂μ, ‖F x‖ ≤ 1 := ae_of_all _ fun x => by
    by_cases ht' : x ∈ t <;> simp [F,ht']
  have eq : μ[F|O] =ᵐ[μ] G := by
    refine (h t ht).trans ?_
    filter_upwards [ce_bound (hk.trans (hh.trans ho)) fi fb] with x hx
    rw [Real.norm_eq_abs,abs_le] at hx
    change v x = max (-1) (min 1 (v x))
    rw [min_eq_right hx.2,max_eq_right hx.1]
  refine ⟨s.indicator G,gm.stronglyMeasurable.indicator hs,
    fun x => (norm_indicator_le_norm_self G x).trans (gb x),?_⟩
  have ie : (s ∩ t).indicator (fun _ => (1:ℝ)) = s.indicator F := by
    funext x
    by_cases h1 : x ∈ s <;> by_cases h2 : x ∈ t <;> simp [F,h1,h2]
  rw [ie]
  refine (condExp_indicator fi (hh _ hs)).trans ?_
  filter_upwards [eq] with x hx
  by_cases h1 : x ∈ s <;> simp [h1,hx]

/-- A test of O can be conditioned on H instead of H joined with C. -/
theorem missing_step (ho : O ≤ m) (hc : C ≤ m) (hh : H ≤ O) (hk : K ≤ H)
    (h : Stable μ C O K) {F : Ω → ℝ} (hm : StronglyMeasurable[O] F) (hi : Integrable F μ) :
    μ[F | H ⊔ C] =ᵐ[μ] μ[F|H] := by
  have gen : H ⊔ C = MeasurableSpace.generateFrom (rect H (fun _ : Unit => C)) := by
    simpa using rect_gen H (fun _ : Unit => C)
  refine Roll.exchange ho (sup_le (hh.trans ho) hc) hh le_sup_left gen (rect_pi _ _) ?_ hm hi
  rintro _ ⟨s,t,hs,ht,rfl⟩
  have eq : (⋂ x : Unit, t x) = t () := by
    ext x
    rw [Set.mem_iInter]
    exact ⟨fun q => q (),fun q a => by cases a; exact q⟩
  rw [eq]
  exact missing_rectangle ho hc hh hk h hs (ht ())

/-- Information available after k successive exposures. -/
def expose (H : MeasurableSpace Ω) (C : ℕ → MeasurableSpace Ω) :
    ℕ → MeasurableSpace Ω
  | 0 => H
  | n+1 => expose H C n ⊔ C n

omit m in
theorem expose_le {C : ℕ → MeasurableSpace Ω} (n : ℕ) (h : H ≤ O) :
    expose H C n ≤ expose O C n := by
  induction n with
  | zero => exact h
  | succ n ih => exact sup_le_sup ih le_rfl

omit m in
theorem le_expose {C : ℕ → MeasurableSpace Ω} (n : ℕ) :
    H ≤ expose H C n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact ih.trans le_sup_left

theorem missing_all (ho : O ≤ m) (hh : H ≤ O)
    {C : ℕ → MeasurableSpace Ω} (n : ℕ)
    (hc : ∀ j < n, C j ≤ m)
    (h : ∀ j < n, ∃ T ≤ expose H C j, Stable μ (C j) (expose O C j) T)
    {F : Ω → ℝ} (hm : StronglyMeasurable[O] F) (hi : Integrable F μ) :
    μ[F | expose H C n] =ᵐ[μ] μ[F|H] := by
  induction n with
  | zero => exact EventuallyEq.rfl
  | succ n ih =>
    have om (j) (hj : j ≤ n) : expose O C j ≤ m := by
      induction j with
      | zero => exact ho
      | succ j hj' =>
        exact sup_le (hj' (Nat.le_of_succ_le hj)) (hc j (Nat.lt_succ_of_le (Nat.le_of_succ_le hj)))
    have lt := Nat.lt_succ_self n
    obtain ⟨T,ht,ha⟩ := h n lt
    refine (missing_step (m := m) (μ := μ) (om n le_rfl) (hc n lt) (expose_le n hh)
      ht ha (hm.mono (le_expose n)) hi).trans ?_
    exact ih (fun j hj => hc j (hj.trans lt))
      (fun j hj => h j (hj.trans lt))

variable [Fintype I]

/-- Conditional product law for the rolled outside planes. First condition
each plane on its own retained slices. Then expose the missing slices
successively using the identities supplied by smaller parent sets. -/
theorem ProductLaw.roll (law : ProductLaw μ H R Q)
    (ho : O ≤ m) (hh : H ≤ O) (hr : ∀ i, R i ≤ O)
    (qa : ∀ i, Q i ≤ A i) (ar : ∀ i, A i ≤ R i)
    {C : ℕ → MeasurableSpace Ω} (n : ℕ)
    (hc : ∀ j < n, C j ≤ m)
    (h : ∀ j < n, ∃ T ≤ expose (H ⊔ ⨆ i, A i) C j, Stable μ (C j) (expose O C j) T) :
    ProductLaw μ (expose (H ⊔ ⨆ i, A i) C n) R A := by
  intro F hm hb
  have fh : StronglyMeasurable[O] (∏ i, F i) :=
    Finset.stronglyMeasurable_prod' _ fun i _ => (hm i).mono (hr i)
  have fi := integrable_prod_bounded (fun i => (hm i).mono ((hr i).trans ho)) hb
  have sub : (H ⊔ ⨆ i, A i) ≤ O := sup_le hh (iSup_le fun i => (ar i).trans (hr i))
  exact (missing_all ho sub n hc h fh fi).trans
    (law.refine_planes (hh.trans ho) (fun i => (hr i).trans ho) qa ar F hm hb)


namespace Scheme
variable {S : Scheme} {X : S.Model}

/-- A smaller roll realized on the same array space. Its tests read C,
its enlarged outside field is O, and its original outside field is
observable in H. No conditional expectation is assumed. -/
def Realized (X : S.Model) (μ : @Measure Ω m) (H O C : MeasurableSpace Ω) : Prop :=
  ∃ (B : S.Model) (f : Arrow X B) (i : ℕ) (z : Ω → (B.L i).X),
    @MeasurePreserving Ω (B.L i).X m (B.L i).m z μ (B.L i).μ ∧
    C ≤ (X.L i).m.comap ((f.proj i).map ∘ z) ∧
    (B.L i).H.comap z = O ∧
    (X.L i).H.comap ((f.proj i).map ∘ z) ≤ H

theorem Realized.step (sat : S.family.Saturated X) (h : Realized X μ H O C) :
    ∃ T ≤ H, Stable μ C O T := by
  obtain ⟨B,f,i,z,hz,hc,he,ht⟩ := h
  have st := stable (μ := μ) sat f i hz
  rw [he] at st
  exact ⟨_,ht,fun s hs => st s (hc s hs)⟩

/-- Product law for a roll using only the existence of smaller rolls as
extensions, their information fields, and the original product law. -/
theorem rolled_product (sat : S.family.Saturated X)
    (law : ProductLaw μ H R Q) (ho : O ≤ m) (hh : H ≤ O) (hr : ∀ i, R i ≤ O)
    (qa : ∀ i, Q i ≤ A i) (ar : ∀ i, A i ≤ R i)
    {C : ℕ → MeasurableSpace Ω} (n : ℕ) (hc : ∀ j < n, C j ≤ m)
    (h : ∀ j < n, Realized X μ (expose (H ⊔ ⨆ i, A i) C j) (expose O C j) (C j)) :
    ProductLaw μ (expose (H ⊔ ⨆ i, A i) C n) R A :=
  law.roll ho hh hr qa ar n hc (fun j hj => (h j hj).step sat)

end Scheme
end Dynamics.JointRotation.Join.Saturation.Inverse
end
end
