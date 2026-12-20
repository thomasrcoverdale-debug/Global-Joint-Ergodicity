import Dynamics.FourthSquare
import Dynamics.AdvanceExtensionRoll

/-!
# Compatible lifts of one supporting graph law

The transition forgets the first axis, so the final axis always records
the same one-layout law. The inverse-limit probability on labels lets us
impose any countable sequence of stagewise conull conditions before
selecting the support point.
-/
open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped Classical
noncomputable section

namespace Dynamics.JointRotation.Join.Ordered

open Regression Saturation

set_option maxHeartbeats 850000
set_option synthInstance.maxSize 1024

section Masks

/-- The suffix mask with one omitted axis, indexed by `n+1`. -/
def Mask.tail : (n : ℕ) → Mask n (n+1)
  | 0 => .skip .nil
  | n+1 => .keep (Mask.tail n)

theorem Mask.tail_eq_suffix (n : ℕ) :
    cast (congrArg (Mask n) (Nat.add_comm 1 n)) (Mask.suffix 1 n) = Mask.tail n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have step {a b : ℕ} (h : a = b) (e : Mask n a) :
        cast (congrArg (Mask (n+1)) (congrArg Nat.succ h)) e.keep =
          (cast (congrArg (Mask n) h) e).keep := by
      subst b
      rfl
    exact (step (Nat.add_comm 1 n) (Mask.suffix 1 n)).trans (congrArg Mask.keep ih)

variable {P : Type}

theorem Mask.tail_const (n : ℕ) (i : P) :
    (Mask.tail n).insert (fun _ => i) (fun _ => i) = fun _ => i := by
  induction n with
  | zero =>
    funext j
    have h : j = Fin.last 0 := Fin.ext (by omega)
    rw [h]
    exact Fin.snoc_last (α := fun _ => P) i Fin.elim0
  | succ n ih =>
    change Fin.snoc (α := fun _ => P) ((Mask.tail n).insert (fun _ => i) (fun _ => i)) i = _
    rw [ih]
    exact Fin.snoc_init_self (fun _ : Fin (n+2) => i)

theorem Mask.tail_last (n : ℕ) (i : P) (w : Fin 1 → P) :
    (Mask.tail (n+1)).insert (fun _ => i) ((Mask.suffix n 1).insert (fun _ => i) w) =
      (Mask.suffix (n+1) 1).insert (fun _ => i) w := by
  simp only [Mask.tail,Mask.suffix,Mask.insert,Fin.init_snoc,Fin.snoc_last,suffix_none]
  erw [Fin.snoc_last]
  erw [suffix_none (Fin.init (fun _ : Fin (n+1) => i)) (Fin.init w)]
  exact congrArg (fun z : Fin (n+1) → P => Fin.snoc (α := fun _ => P) z (w (Fin.last 0))) (Mask.tail_const n i)

theorem Mask.tail_cat (n : ℕ) (i : P) (c : Fin n → P) (w : Fin 1 → P) :
    (Mask.tail (n+1)).insert (fun _ => i) (cat c 1 w) =
      cat ((Mask.tail n).insert (fun _ => i) c) 1 w := by
  simp only [Mask.tail,Mask.insert,cat,Fin.init_snoc,Fin.snoc_last]
  erw [Fin.snoc_last]
  rfl

end Masks

variable {ι X K : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X}
  [IsProbabilityMeasure μ] {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ}
  [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K] [CompactSpace K]
  [MetrizableSpace K] [SecondCountableTopology K] {code : X → K}
  {u : Ultrafilter ℕ} {m : ℕ}

attribute [local instance high] labelMeas labelBorel labelCompact labelMetric
variable {hu : ∀ i, Pres μ (U i)} {hc : Measurable code}
  {σ : ∀ n, Measure (Label ι K n)}

namespace Tower

def forget (i : Slots ι) : Label ι K (m+1) → Label ι K m :=
  (Mask.tail m).project (fun _ => i)

def last (i : Slots ι) : Label ι K (m+1) → Label ι K 1 :=
  (Mask.suffix m 1).project (fun _ => i)

def earlier (i : Slots ι) : Label ι K (m+1) → Label ι K m :=
  (Mask.prefix m 1).project (fun _ => i)

def states (s : Finset (Slots ι)) (ω : Label ι K (m+1)) : ProbabilityMeasure (s → Cube ι K m) :=
  columnLaw (fun i : s => fun _ : Fin 1 => i.val) ω

omit [MetrizableSpace K] [CompactSpace K] in
theorem last_forget (i : Slots ι) (ω : Label ι K (m+2)) :
    last i (forget i ω) = last i ω := by
  apply ProbabilityMeasure.toMeasure_injective
  unfold last forget Mask.project
  rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,
    ProbabilityMeasure.toMeasure_map,Measure.map_map ((Mask.suffix m 1).restrict_cont _).measurable
      ((Mask.tail (m+1)).restrict_cont _).measurable]
  exact congrArg (Measure.map · ω.toMeasure) (funext fun y => funext fun w =>
    congrArg y (Mask.tail_last m i w))

omit [MetrizableSpace K] [CompactSpace K] in
theorem earlier_forget (i : Slots ι) (ω : Label ι K (m+2)) :
    forget i (earlier i ω) = earlier i (forget i ω) := by
  apply ProbabilityMeasure.toMeasure_injective
  unfold earlier forget Mask.project
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map ((Mask.tail m).restrict_cont _).measurable
      ((Mask.prefix (m+1) 1).restrict_cont _).measurable,
    Measure.map_map ((Mask.prefix m 1).restrict_cont _).measurable
      ((Mask.tail (m+1)).restrict_cont _).measurable]
  have e {n : ℕ} (c : Fin n → Slots ι) :
      (Mask.prefix n 1).insert (fun _ => i) c = cat c 1 (fun _ => i) := by
    have h : cat (fun _ : Fin n => i) 1 (fun _ => i) = fun _ => i := by
      simp only [cat]
      exact Fin.snoc_init_self (fun _ : Fin (n+1) => i)
    exact h ▸ insert_prefix (fun _ : Fin n => i) (fun _ : Fin 1 => i) c
  apply congrArg (Measure.map · ω.toMeasure)
  funext y c
  simp only [Function.comp_apply,Mask.restrict,e,Mask.tail_cat]

omit [MetrizableSpace K] [CompactSpace K] in
theorem states_forget (i : Slots ι) (s : Finset (Slots ι)) (ω : Label ι K (m+2)) :
    MeasurePreserving (fun y j => (Mask.tail m).restrict (fun _ => i) (y j))
      (states s ω).toMeasure (states s (forget i ω)).toMeasure := by
  have hm : Measurable (fun y : s → Cube ι K (m+1) => fun j =>
      (Mask.tail m).restrict (fun _ => i) (y j)) :=
    measurable_pi_lambda _ fun j => ((Mask.tail m).restrict_cont _).measurable.comp
      (measurable_pi_apply j)
  refine ⟨hm,?_⟩
  unfold states columnLaw forget Mask.project
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map hm (columns_meas _ _),
    Measure.map_map (columns_meas _ _) ((Mask.tail (m+1)).restrict_cont _).measurable]
  apply congrArg (Measure.map · ω.toMeasure)
  funext y j c
  simp only [Function.comp_apply,columns,Mask.restrict,Mask.tail_cat]

end Tower
end Dynamics.JointRotation.Join.Ordered

namespace Dynamics.JointRotation.Join.Ordered.Tower

open Regression Saturation

set_option maxHeartbeats 950000
set_option synthInstance.maxSize 1024

/-- A probability on compatible sequences with all the specified stage laws. -/
theorem compatible_law {A : ℕ → Type} [∀ n, MeasurableSpace (A n)]
    [∀ n, StandardBorelSpace (A n)] (π : ∀ n, Measure (A n))
    [∀ n, IsProbabilityMeasure (π n)] (p : ∀ n, A (n+1) → A n)
    (h : ∀ n, MeasurePreserving (p n) (π (n+1)) (π n)) :
    ∃ ν : Measure {a : ∀ n, A n // ∀ n, p n (a (n+1)) = a n}, IsProbabilityMeasure ν ∧
      ∀ n, MeasurePreserving (fun a => a.val n) ν (π n) := by
  let L : ℕ → Level := fun n => {
    X := A n
    μ := π n
    H := inferInstanceAs (MeasurableSpace (A n))
    sub := le_rfl }
  let e : ∀ n, Link (L n) (L (n+1)) := fun n => {
    map := p n
    preserve := h n
    field := (h n).measurable }
  haveI : ∀ n, StandardBorelSpace (L n).X :=
    fun n => inferInstanceAs (StandardBorelSpace (A n))
  exact Inverse.exists_law e

variable {ι X K : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X}
  [IsProbabilityMeasure μ] {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ}
  [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K] [CompactSpace K]
  [MetrizableSpace K] [SecondCountableTopology K] {code : X → K}
  {u : Ultrafilter ℕ} {m : ℕ}

attribute [local instance high] labelMeas labelBorel labelCompact labelMetric
variable {hu : ∀ i, Pres μ (U i)} {hc : Measurable code}
  {σ : ∀ n, Measure (Label ι K n)}

abbrev Path (K : Type) [MeasurableSpace K] [TopologicalSpace K] [BorelSpace K]
    [SecondCountableTopology K] (i : Slots ι) :=
  {ω : ∀ m, Label ι K (m+1) // ∀ m, forget i (ω (m+1)) = ω m}

omit [MetrizableSpace K] [CompactSpace K] in
theorem Path.same (i : Slots ι) (ω : Path K i) (n : ℕ) :
    last i (ω.val n) = last i (ω.val 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact (last_forget i (ω.val (n+1))).symm.trans
      ((congrArg (last i) (ω.property n)).trans ih)

omit [MetrizableSpace K] [CompactSpace K] in
theorem Path.prefix (i : Slots ι) (ω : Path K i) (n : ℕ) :
    MeasurePreserving ((Mask.tail n).restrict (fun _ => i))
      (earlier i (ω.val (n+1))).toMeasure (earlier i (ω.val n)).toMeasure := by
  have e := (earlier_forget i (ω.val (n+1))).trans (congrArg (earlier i) (ω.property n))
  exact ⟨((Mask.tail n).restrict_cont _).measurable,congrArg ProbabilityMeasure.toMeasure e⟩

omit [MetrizableSpace K] [CompactSpace K] in
theorem Path.columns (i : Slots ι) (ω : Path K i) (s : Finset (Slots ι)) (n : ℕ) :
    MeasurePreserving (fun y j => (Mask.tail n).restrict (fun _ => i) (y j))
      (states s (ω.val (n+1))).toMeasure (states s (ω.val n)).toMeasure := by
  have e := states_forget i s (ω.val (n+1))
  rwa [ω.property n] at e

/-- Ambient probability space of all ordered labels with the first-axis
transition. Each coordinate has the original ordered distribution. -/
theorem path_law (hσ : ∀ n, Dist hu hc ρ u (σ n)) (hl : ∀ k, Law (ρ k))
    (co : ∀ i j, Commute (U i) (U j)) (i : Slots ι) :
    ∃ ν : Measure (Path K i), IsProbabilityMeasure ν ∧
      ∀ n, MeasurePreserving (fun ω => ω.val n) ν (σ (n+1)) := by
  haveI : ∀ n, IsProbabilityMeasure (σ n) := fun n => (hσ n).1
  exact compatible_law (A := fun n => Label ι K (n+1)) (fun n => σ (n+1))
    (fun _ => forget i) (fun n => (hσ (n+2)).face_label (hσ (n+1)) hl co (Mask.tail (n+1))
      (fun _ => i))

theorem path_standard (i : Slots ι) : StandardBorelSpace (Path K i) := by
  have h : MeasurableSet {ω : ∀ n, Label ι K (n+1) | ∀ n, forget i (ω (n+1)) = ω n} := by
    rw [Set.setOf_forall]
    refine MeasurableSet.iInter fun n => ?_
    have f : Measurable (fun ω : ∀ k, Label ι K (k+1) => forget i (ω (n+1))) :=
      ((Mask.tail (n+1)).project_cont (fun _ => i)).measurable.comp (measurable_pi_apply (n+1))
    exact f.stronglyMeasurable.measurableSet_eq_fun (measurable_pi_apply n).stronglyMeasurable
  exact h.standardBorel

end Dynamics.JointRotation.Join.Ordered.Tower

namespace Dynamics.JointRotation.Join.Ordered.Tower

open Regression

set_option maxHeartbeats 950000
set_option synthInstance.maxSize 1024

variable {ι X K : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X}
  [IsProbabilityMeasure μ] {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ}
  [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K] [CompactSpace K]
  [MetrizableSpace K] [SecondCountableTopology K] {code : X → K}
  {u : Ultrafilter ℕ} {m : ℕ}

attribute [local instance high] labelMeas labelBorel labelCompact labelMetric
variable {hu : ∀ i, Pres μ (U i)} {hc : Measurable code}
  {σ : ∀ n, Measure (Label ι K n)}

theorem stage_lift (hσ : ∀ n, Dist hu hc ρ u (σ n)) (hl : ∀ k, Law (ρ k))
    (co : ∀ i j, Commute (U i) (U j)) (T : Action U code) (s : Finset (Slots ι))
    (i : Slots ι) (n : ℕ) :
    ∀ᵐ ω ∂σ (n+1), PrefixLift hu hc T s (flatten (last i ω)) (earlier i ω) (states s ω) := by
  let j := fun a : s => fun _ : Fin 1 => a.val
  let z := fun _ : Fin (n+1) => i
  have ha := (hσ (n+1)).slot_events (hσ 1) hl co T z j
  have hp := (hσ (n+1)).face_label (hσ n) hl co (Mask.prefix n 1) z
  have hm := hp.quasiMeasurePreserving.ae ((hσ n).layouts co T s)
  filter_upwards [ha,hm] with ω h h'
  refine ⟨h.1,h'.1,fun c => (h'.2 c).1,fun c => (h.2 c).1,?_,fun c => (h'.2 c).2⟩
  intro c
  have r1 : Measurable (fun y : Cube ι K 1 => fun a : Slots ι => y (fun _ => a)) :=
    measurable_pi_lambda _ fun _ => measurable_pi_apply _
  have r2 : Measurable (fun y : Slots ι → K => fun a : s => y a.val) :=
    measurable_pi_lambda _ fun _ => measurable_pi_apply _
  have e : (keep s (flatten (last i ω))).toMeasure =
      (last i ω).toMeasure.map (fun y a => y (j a)) := Measure.map_map r2 r1
  rw [e]
  exact (h.2 c).2

/-- Conditional on almost every one-axis label we can require a compatible
path, all finite-stage assertions and even a conull restriction on the
whole path. No measurability of the assertions themselves is needed. -/
theorem lifts (hσ : ∀ n, Dist hu hc ρ u (σ n)) (hl : ∀ k, Law (ρ k))
    (co : ∀ i j, Commute (U i) (U j)) (T : Action U code) (s : Finset (Slots ι))
    (i : Slots ι) {ν : Measure (Path K i)} [IsProbabilityMeasure ν]
    (law : ∀ n, MeasurePreserving (fun ω => ω.val n) ν (σ (n+1)))
    {Good : ∀ n, Label ι K (n+1) → Prop} (hg : ∀ n, ∀ᵐ ω ∂σ (n+1), Good n ω)
    {Whole : Path K i → Prop} (hw : ∀ᵐ ω ∂ν, Whole ω) :
    ∀ᵐ β ∂σ 1, ∃ ω : Path K i, Whole ω ∧ ∀ n, Good n (ω.val n) ∧
      last i (ω.val n) = β ∧ PrefixLift hu hc T s (flatten β) (earlier i (ω.val n))
        (states s (ω.val n)) := by
  haveI := path_standard (K := K) i
  have all := ae_all_iff.mpr fun n =>
    (law n).quasiMeasurePreserving.ae ((hg n).and (stage_lift hσ hl co T s i n))
  have h := ((hσ 1).face_label (hσ 1) hl co (Mask.suffix 0 1) (fun _ => i)).comp (law 0)
  have ht := Plane.ae_sections h.measurable (hw.and all)
  rw [h.map_eq] at ht
  filter_upwards [ht] with β hβ
  obtain ⟨ω,hω,whole,hg'⟩ := hβ
  refine ⟨ω,whole,fun n => ⟨(hg' n).1,?_,?_⟩⟩
  · exact (Path.same i ω n).trans hω
  · rw [← show last i (ω.val n) = β from (Path.same i ω n).trans hω]
    exact (hg' n).2

/-- Select an occurring final law with nonzero test while retaining every
stage condition. The countable profile family may live on the full path. -/
theorem select (hσ : ∀ n, Dist hu hc ρ u (σ n)) (hl : ∀ k, Law (ρ k))
    (co : ∀ i j, Commute (U i) (U j)) (T : Action U code) (s : Finset (Slots ι))
    (i : Slots ι) {ν : Measure (Path K i)} [IsProbabilityMeasure ν]
    (law : ∀ n, MeasurePreserving (fun ω => ω.val n) ν (σ (n+1)))
    {Good : ∀ n, Label ι K (n+1) → Prop} (hg : ∀ n, ∀ᵐ ω ∂σ (n+1), Good n ω)
    {Whole : Path K i → Prop} (hw : ∀ᵐ ω ∂ν, Whole ω)
    {δ : Measure (Slots ι → K)}
    (nested : NestedLimit (fun n => twice (ρ n)) u (pointLaw hu hc) δ)
    {F : (Slots ι → K) → ℂ} (hf : Continuous F) (hn : (∫ y, F y ∂δ) ≠ 0)
    {J : Type} [Countable J] (P : J → Set (Path K i)) :
    ∃ (β : Label ι K 1) (ω : Path K i), Whole ω ∧ RobustProfiles ν P ω ∧
      Occurs (fun n => twice (ρ n)) u (pointLaw hu hc) (flatten β) ∧
      (∫ y, F y ∂(flatten β).toMeasure) ≠ 0 ∧
      ∀ n, Good n (ω.val n) ∧ last i (ω.val n) = β ∧
        PrefixLift hu hc T s (flatten β) (earlier i (ω.val n)) (states s (ω.val n)) := by
  have h := lifts hσ hl co T s i law hg (hw.and (ae_robust_profiles ν P))
  have hp := (hσ 1).face_label (hσ 1) hl co (Mask.suffix 0 1) (fun _ => i)
  obtain ⟨β,⟨ω,⟨w,r⟩,all⟩,_,occ,nz⟩ := (hσ 1).select_label (m := 0) (hσ 1) hl co
    (fun _ => i) nested hf hn (hp.quasiMeasurePreserving.ae h) (fun _ : Unit => Set.univ)
  exact ⟨_,ω,w,r,occ,nz,all⟩

end Dynamics.JointRotation.Join.Ordered.Tower

namespace Dynamics.JointRotation.Join.Obstruction

open Ordered Ordered.Regression
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 1024
attribute [local instance high] Ordered.labelMeas Ordered.labelBorel Ordered.labelCompact Ordered.labelMetric

variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X}
  [IsProbabilityMeasure μ] {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ}

/-- A nonzero supporting law with a single compatible sequence of full
labels. Projecting away the first axis also links their prefix measures
and retained tuple laws by `Tower.Path.prefix` and `Tower.Path.columns`. -/
theorem selection_tower (o : Obstruction μ U ρ) (hl : ∀ k, Law (ρ k))
    (co : ∀ i j, Commute (U i) (U j)) :
    ∃ (β : Label ι (Model U o.R) 1) (ω : Tower.Path (Model U o.R) o.i),
      Occurs (fun n => twice (ρ n)) o.u o.graphs (flatten β) ∧
      tensorValue (fun j : o.s => sensor j.val) (keep o.s (flatten β)) ≠ 0 ∧
      ∀ m, Tower.last o.i (ω.val m) = β ∧
        PrefixLift o.hu o.hc (shiftAction o.hb U) o.s (flatten β)
          (Tower.earlier o.i (ω.val m)) (Tower.states o.s (ω.val m)) := by
  letI : CompactSpace (Metric.closedBall (0:ℂ) o.R) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  obtain ⟨σ,hσ⟩ := distributions o.hu o.hc hl o.u
  obtain ⟨ν,hν,law⟩ := Tower.path_law hσ hl co o.i
  obtain ⟨β,ω,_,_,occ,nz,all⟩ := Tower.select hσ hl co (shiftAction o.hb U) o.s o.i law
    (Good := fun _ _ => True) (fun _ => ae_of_all _ fun _ => trivial)
    (Whole := fun _ => True) (ae_of_all _ fun _ => trivial)
    o.nested o.test_cont o.test_nonzero (fun _ : Unit => Set.univ)
  refine ⟨β,ω,occ,?_,fun n => (all n).2⟩
  rw [keep_value _ _ _ sensor_cont]
  exact nz

end Dynamics.JointRotation.Join.Obstruction
