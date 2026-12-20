import Dynamics.FifthSaturationAxes
import Dynamics.FifthMeanInitial

/-! The ground object of the saturation construction on graph-labelled
arrays with their canonical maximal distal parameters. -/

open MeasureTheory Filter Topology TopologicalSpace ProbabilityTheory
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Saturation.Inverse.Ordered
open Dynamics.JointRotation.Join.Ordered
open Relative
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 1024

namespace Cut
variable {I : Type} {i j : ℕ}

def mask : {i j : ℕ} → Cut I i j → Mask j i
  | _,_,nil => .nil
  | _,_,keep f => .keep (mask f)
  | _,_,fix f _ => .skip (mask f)

def word (r : I) : {i j : ℕ} → Cut I i j → (Fin i → I)
  | _,_,nil => Fin.elim0
  | _,_,keep f => Fin.snoc (word r f) r
  | _,_,fix f c => Fin.snoc (word r f) c

theorem mask_word (r : I) (f : Cut I i j) (w : Fin j → I) :
    f.mask.insert (f.word r) w = f.insert w := by
  induction f with
  | nil => rfl
  | keep f ih => simp only [mask,word,Mask.insert,Fin.init_snoc,ih,insert]
  | fix f c ih => simp only [mask,word,Mask.insert,Fin.init_snoc,Fin.snoc_last,ih,insert]

theorem mask_freeze (r : I) (f : Cut I i j) : (f.freeze r).mask = f.mask := by
  induction f with
  | nil => rfl
  | keep f ih => exact congrArg Mask.keep ih
  | fix f _ ih => exact congrArg Mask.skip ih

end Cut

variable {ι X K : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X}
  [IsProbabilityMeasure μ] {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ}
  [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K] [CompactSpace K]
  [MetrizableSpace K] [SecondCountableTopology K] {code : X → K}
  {u : Ultrafilter ℕ} {s : Finset (Slots ι)} {i j k : ℕ}

attribute [local instance high] labelMeas labelBorel labelCompact labelMetric

abbrev select (f : Cut (Slots ι) i j) (y : Cube ι K i) : Cube ι K j :=
  y ∘ f.insert

omit [Fintype ι] [MeasurableSpace K] [BorelSpace K] [CompactSpace K]
  [MetrizableSpace K] [SecondCountableTopology K] in
theorem select_cont (f : Cut (Slots ι) i j) : Continuous (select (K := K) f) :=
  continuous_pi fun _ => continuous_apply _

omit [Fintype ι] [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K] [CompactSpace K] [MetrizableSpace K] [SecondCountableTopology K] in
theorem select_mask (r : Slots ι) (f : Cut (Slots ι) i j) :
    select (K := K) f = f.mask.restrict (f.word r) := by
  funext y w
  simp only [select,Function.comp_apply,Mask.restrict,Cut.mask_word]

def project (f : Cut (Slots ι) i j) (θ : Label ι K i) : Label ι K j :=
  θ.map (select_cont f).measurable.aemeasurable

omit [CompactSpace K] [MetrizableSpace K] in
theorem project_mask (r : Slots ι) (f : Cut (Slots ι) i j) :
    project (K := K) f = f.mask.project (f.word r) := by
  funext θ
  apply ProbabilityMeasure.toMeasure_injective
  change θ.toMeasure.map (select f) = θ.toMeasure.map (f.mask.restrict (f.word r))
  rw [select_mask r]

omit [CompactSpace K] [MetrizableSpace K] in
theorem project_id : project (K := K) (.identity i : Cut (Slots ι) i i) = id := by
  funext θ
  apply ProbabilityMeasure.toMeasure_injective
  change θ.toMeasure.map (select (Cut.identity i)) = θ.toMeasure
  rw [show select (K := K) (Cut.identity i : Cut (Slots ι) i i) = id by
    funext y w; simp only [select,Function.comp_apply,Cut.identity_insert,id_eq],Measure.map_id]

omit [CompactSpace K] [MetrizableSpace K] in
theorem project_comp (f : Cut (Slots ι) i j) (g : Cut (Slots ι) j k) (θ : Label ι K i) :
    project (f.comp g) θ = project g (project f θ) := by
  apply ProbabilityMeasure.toMeasure_injective
  change θ.toMeasure.map (select (f.comp g)) = (θ.toMeasure.map (select f)).map (select g)
  rw [Measure.map_map (select_cont g).measurable (select_cont f).measurable]
  apply congrArg (Measure.map · θ.toMeasure)
  funext y w
  simp only [select,Function.comp_apply,Cut.comp_insert]

omit [MeasurableSpace X] [Fintype ι] in
theorem group_comm (co : ∀ i j, Commute (U i) (U j)) (g h : group U) :
    Commute g.val h.val := by
  obtain ⟨h,hh⟩ := h
  change Commute g.val h
  change h ∈ Subgroup.closure (Set.range U) at hh
  induction hh using Subgroup.closure_induction_left with
  | one => exact Commute.one_right _
  | mul_left a ha b _ hb =>
    obtain ⟨i,rfl⟩ := ha
    exact (show Commute g.val (U i) by simpa using generator_commutes co i 1 g).mul_right hb
  | inv_mul_cancel a ha b _ hb =>
    obtain ⟨i,rfl⟩ := ha
    exact (show Commute g.val (U i) by simpa using generator_commutes co i 1 g).inv_right.mul_right hb

/-- Inputs available on the compact coding of a minimal failure. The
laws are the ordered distributions, with no assumption on their distal fields. -/
structure Data (μ : Measure X) [IsProbabilityMeasure μ] (U : ι → Equiv.Perm X)
    (ρ : ℕ → Times ι → ℝ) (code : X → K) (u : Ultrafilter ℕ) (s : Finset (Slots ι)) where
  hu : ∀ i, Pres μ (U i)
  hc : Measurable code
  hl : ∀ k, Law (ρ k)
  co : ∀ i j, Commute (U i) (U j)
  bad : Minimal μ U ρ u s
  σ : ∀ n, Measure (Label ι K n)
  dist : ∀ n, Dist hu hc ρ u (σ n)
  action : group U →* Equiv.Perm K
  cont : ∀ g, Continuous ⇑(action g)
  equiv : ∀ g x, code (g.val x) = action g (code x)
  chosen : ι
  ref : Slots ι

namespace Data
variable (A : Data μ U ρ code u s)

abbrev gen := A.action (generator U A.chosen)

omit [CompactSpace K] [MetrizableSpace K] in
theorem continuous_power (z : ℤ) : Continuous ⇑(A.gen ^ z) := by
  rw [gen,← map_zpow]
  exact A.cont _

omit [CompactSpace K] [MetrizableSpace K] in
theorem encoded_power (z : ℤ) (x : X) :
    code ((U A.chosen ^ z) x) = (A.gen ^ z) (code x) := by
  rw [gen,← map_zpow,← A.equiv,Subgroup.coe_zpow]
  rfl

instance prob (i : ℕ) : IsProbabilityMeasure (A.σ i) := (A.dist i).1

theorem invariant (g : group U) :
    ∀ᵐ θ ∂A.σ i, MeasurePreserving (diagonal ⇑(A.action g)) θ.toMeasure θ.toMeasure := by
  have ht : Continuous (diagonal (ι := ι) (n := i) ⇑(A.action g)) := diagonal_cont (A.cont _)
  have atomEq (b : Fin i → PairTimes ι) :
      (atom A.hu A.hc b).map ht.measurable.aemeasurable = atom A.hu A.hc b := by
    apply ProbabilityMeasure.toMeasure_injective
    change (μ.map (cube U code b)).map (diagonal ⇑(A.action g)) = μ.map (cube U code b)
    have he : diagonal ⇑(A.action g) ∘ cube U code b = cube U code b ∘ g.val := by
      funext x w
      let h := (List.ofFn (fun r => move U (b r) (w r))).prod
      change A.action g (code (h.val x)) = code (h.val (g.val x))
      rw [← A.equiv,← Equiv.Perm.mul_apply,← Equiv.Perm.mul_apply,(group_comm A.co g h).eq]
    rw [Measure.map_map ht.measurable (cube_meas A.hu A.hc b),he,
      ← Measure.map_map (cube_meas A.hu A.hc b) (group_pres A.hu g).measurable,
      (group_pres A.hu g).map_eq]
  filter_upwards [(A.dist i).on_atoms (ProbabilityMeasure.continuous_map ht)
    continuous_id atomEq] with θ h
  exact ⟨ht.measurable,congrArg ProbabilityMeasure.toMeasure h⟩

def face (f : Cut (Slots ι) i j) (g : group U) : State ι K i → State ι K j :=
  Prod.map (project (f.freeze A.ref)) (diagonal ⇑(A.action g) ∘ select f)

omit [CompactSpace K] in
theorem labels (f : Cut (Slots ι) i j) :
    MeasurePreserving (project (f.freeze A.ref)) (A.σ i) (A.σ j) := by
  rw [project_mask A.ref]
  exact (A.dist i).face_label (A.dist j) A.hl A.co _ _

theorem conditional (f : Cut (Slots ι) i j) (g : group U) :
    ∀ᵐ θ ∂A.σ i, MeasurePreserving (diagonal ⇑(A.action g) ∘ select f)
      θ.toMeasure (project (f.freeze A.ref) θ).toMeasure := by
  filter_upwards [A.invariant (i := i) g,
    (A.dist i).conditional_faces A.co f.mask ((f.freeze A.ref).word A.ref)] with θ ht h
  have hs : MeasurePreserving (select f) θ.toMeasure (project (f.freeze A.ref) θ).toMeasure := by
    rw [project_mask A.ref,Cut.mask_freeze,select_mask A.ref]
    exact ⟨(f.mask.restrict_cont _).measurable,h _⟩
  exact hs.comp ht

theorem preserve (f : Cut (Slots ι) i j) (g : group U) :
    MeasurePreserving (A.face f g) (initial (A.σ i)) (initial (A.σ j)) :=
  transport (A.prob i) (A.prob j) (A.labels f)
    ((diagonal_cont (A.cont g)).measurable.comp (select_cont f).measurable)
    ((A.conditional f g).mono fun _ h => h.map_eq)

def levels (n : ℕ) : Level where
  X := State ι K n
  μ := initial (A.σ n)
  H := parameters (A.σ n) A.gen
  sub := distalField_le _ _

def ground : Ground (Slots ι) (group U) where
  L := A.levels
  std n := array_standard (ι := ι) (K := K) (d := n)
  support := s
  ref := A.ref
  face := A.face
  preserve := A.preserve
  refl n x := by
    change Prod.map (project ((Cut.identity n).freeze A.ref))
      (diagonal ⇑(A.action 1) ∘ select (Cut.identity n)) (x : State ι K n) = x
    rw [Cut.freezeId,project_id,map_one]
    refine Prod.ext rfl ?_
    funext w
    change x.2 ((Cut.identity n).insert w) = x.2 w
    rw [Cut.identity_insert]
  comp f g t v x := by
    unfold face
    rw [Cut.freezeComp,map_mul]
    refine Prod.ext (project_comp _ _ _) ?_
    funext w
    change A.action v (A.action t (x.2 ((f.comp g).insert w))) =
      A.action v (A.action t (x.2 (f.insert (g.insert w))))
    rw [Cut.comp_insert]

def raw : Raw A.ground.diagram where
  base := A.ground.root
  label _ := globals _ _
  sub _ := globals_le

theorem restrict_param (f : Cut (Slots ι) i j) (g : group U) :
    (parameters (A.σ j) A.gen).comap (A.face f g) ≤ parameters (A.σ i) A.gen := by
  apply distalField_comap_le (T := stateAction ι i A.gen) (A.preserve f g)
    ((A.dist j).pres_state A.co A.chosen A.gen A.continuous_power A.encoded_power)
  intro x
  refine Prod.ext rfl ?_
  funext w
  have comm : Commute g (generator U A.chosen) :=
    Subtype.ext (group_comm A.co g _).eq
  exact congrArg (fun p : Equiv.Perm K => p (x.2 (f.insert w))) (comm.map A.action).eq

omit [CompactSpace K] [MetrizableSpace K] in
theorem last_face (n : ℕ) (b : Slots ι) :
    A.face (.fix (.identity n) b) 1 = Dynamics.JointRotation.Join.Ordered.plane (K := K) A.ref b := by
  unfold face
  rw [map_one,Cut.freeze,Cut.freezeId]
  funext x
  refine Prod.ext ?_ ?_
  · apply ProbabilityMeasure.toMeasure_injective
    change x.1.toMeasure.map (select (.fix (.identity n) A.ref)) =
      x.1.toMeasure.map (Dynamics.JointRotation.Join.Ordered.read A.ref)
    apply congrArg (Measure.map · x.1.toMeasure)
    funext y w
    simp only [select,Dynamics.JointRotation.Join.Ordered.read,Function.comp_apply,Cut.insert,Cut.identity_insert]
  · funext w
    change x.2 ((Cut.fix (.identity n) b).insert w) = x.2 (Fin.snoc w b)
    rw [Cut.insert,Cut.identity_insert]

theorem generate (T : A.ground.Tests) (n : ℕ) :
    ((A.ground.layout T).observed n Set.univ).read A.raw = (A.levels n).m := by
  refine le_antisymm (Field.sub _ _) ?_
  let H := ((A.ground.layout T).observed n Set.univ).read A.raw
  have fst : Measurable[H] (Prod.fst : State ι K n → Label ι K n) :=
    Measurable.of_comap_le (show globals _ _ ≤ H from le_sup_left)
  have snd : Measurable[H] (Prod.snd : State ι K n → Cube ι K n) := by
    apply measurable_pi_lambda
    intro w
    have hm : Measurable[H] (A.face (Cut.vertex n w) 1) := by
      apply Measurable.of_comap_le
      let F := fun v : (Set.univ : Set (Fin n → Slots ι)) =>
        (stateField (K := K) (ι := ι) 0).comap (A.face (Cut.vertex n v) 1)
      exact (le_iSup F ⟨w,Set.mem_univ _⟩).trans (show iSup F ≤ H from le_sup_right)
    have h := (measurable_pi_apply (Fin.elim0 : Fin 0 → Slots ι)).comp hm.snd
    have ex : (fun x : State ι K n => x.2 w) =
        (fun x : State ι K n => (A.face (Cut.vertex n w) 1 x).2 Fin.elim0) := by
      funext x
      change x.2 w = A.action 1 (x.2 ((Cut.vertex n w).insert Fin.elim0))
      rw [Cut.vertex_insert,map_one]
      rfl
    change Measurable[H] (fun x : State ι K n => x.2 w)
    rw [ex]
    exact h
  have idm : Measurable[H] (id : State ι K n → State ι K n) := fst.prodMk snd
  have h := idm.comap_le
  rw [MeasurableSpace.comap_id] at h
  exact h

theorem face_law (f : Cut (Slots ι) i j) (g : group U) :
    ProductLaw (initial (A.σ i)) (globals _ _)
      (fun _ : Unit => (stateField (K := K) (ι := ι) j).comap (A.face f g))
      (fun _ : Unit => (globals _ _).comap (A.face f g)) := by
  intro F hm hb
  rw [Fintype.prod_unique,Fintype.prod_unique]
  let p := A.face f g
  have hp := A.preserve f g
  obtain ⟨G,hG,hF⟩ := StronglyMeasurable.exists_eq_measurable_comp
    (mY := stateField (K := K) (ι := ι) j) (f := p) (hm default)
  rw [hF]
  obtain ⟨b,hb⟩ := hb default
  have hi : Integrable G (initial (A.σ j)) := by
    apply (hp.integrable_comp hG.aestronglyMeasurable).mp
    exact (integrable_const b).mono' (hG.comp_measurable hp.measurable).aestronglyMeasurable
      (by rw [hF] at hb; exact hb)
  have hip := (hp.integrable_comp hG.aestronglyMeasurable).mpr hi
  have he := transfer_ce (B := A.levels j) hp globals_le hi
  have hu := regression (hG.comp_measurable hp.measurable) hip
  have hd := hp.quasiMeasurePreserving.ae_eq (regression hG hi)
  refine hu.trans (EventuallyEq.trans ?_ (he.trans hd).symm)
  have fst : MeasurePreserving Prod.fst (initial (A.σ i)) (A.σ i) :=
    ⟨measurable_fst,Measure.fst_compProd _ _⟩
  filter_upwards [fst.quasiMeasurePreserving.ae (A.conditional f g)] with x h
  let b := project (f.freeze A.ref) x.1
  let F' := fun y => G (b,y)
  have hm' : StronglyMeasurable F' := hG.comp_measurable measurable_prodMk_left
  have heq := integral_map (μ := x.1.toMeasure) h.measurable.aemeasurable hm'.aestronglyMeasurable
  rw [h.map_eq] at heq
  exact heq.symm

/-- The only remaining condition in admission of the original graph
object concerns the specified original-coordinate regressions. -/
theorem admissible (T : A.ground.Tests)
    (fixed : ∀ {i} (H : Field A.ground.diagram i) F K, T H F K →
      Integrable F (initial (A.σ i)) →
      (initial (A.σ i))[F | H.read A.raw] =ᵐ[initial (A.σ i)] K) :
    Admissible (A.ground.layout T) A.raw where
  original _ _ := rfl
  synchronize := by
    intro i j f g h
    change f.1.freeze A.ref = g.1.freeze A.ref at h
    rintro _ ⟨t,_,rfl⟩
    change (A.face f.1 f.2) ⁻¹' (Prod.fst ⁻¹' t) =
      (A.face g.1 g.2) ⁻¹' (Prod.fst ⁻¹' t)
    unfold face
    rw [h]
    rfl
  included n := parameters_globals (A.σ n) A.gen
  restrictLabel := by
    intro i j f
    rintro _ ⟨_,⟨t,ht,rfl⟩,rfl⟩
    exact ⟨_,(A.labels f.1).measurable ht,rfl⟩
  restrictParam f := A.restrict_param f.1 f.2
  generate := A.generate T
  common i b := by
    change (globals _ _).comap (A.face (.fix (.identity i) b) 1) =
      (globals _ _).comap (A.face (.fix (.identity i) A.ref) 1)
    rw [A.last_face,A.last_face,globals,MeasurableSpace.comap_comp,
      MeasurableSpace.comap_comp]
    rfl
  face f := A.face_law f.1 f.2
  lower i J hj := by
    change ProductLaw (initial (A.σ (i+1)))
      ((globals _ _).comap (A.face (.fix (.identity i) A.ref) 1))
      (fun b : J => (stateField i).comap (A.face (.fix (.identity i) b) 1))
      (fun b : J => (globals _ _).comap (A.face (.fix (.identity i) b) 1))
    simp only [A.last_face,globals,MeasurableSpace.comap_comp]
    have h := ((A.dist (i+1)).both_products (A.dist i) A.bad hj A.ref A.co A.chosen
      A.gen A.continuous_power A.encoded_power).1
    simp only [globals,MeasurableSpace.comap_comp] at h
    exact h
  upper i J hj := by
    change ProductLaw (initial (A.σ (i+1))) (parameters (A.σ (i+1)) A.gen)
      (fun b : J => (stateField i).comap (A.face (.fix (.identity i) b) 1))
      (fun b : J => (parameters (A.σ i) A.gen).comap (A.face (.fix (.identity i) b) 1))
    simp only [A.last_face]
    exact ((A.dist (i+1)).both_products (A.dist i) A.bad hj A.ref A.co A.chosen
      A.gen A.continuous_power A.encoded_power).2
  regression H F K h hi := fixed H F K h hi

/-- A list is valid when the regression and each iterated prefix pullback
hold on the original arrays. No knowledge of an extension is required. -/
def Valid (T : A.ground.Tests) : Prop :=
  ∀ {i} (H : Field A.ground.diagram i) F K, A.ground.Lifted T H F K →
    Integrable F (initial (A.σ i)) →
    (initial (A.σ i))[F | H.read A.raw] =ᵐ[initial (A.σ i)] K

/-- Keep *all* the valid lists at once. This avoids having to choose a
countable test family or to build a new extension when adding a test. -/
def allValid : A.ground.Tests := fun H F K =>
  ∃ T : A.ground.Tests, A.Valid T ∧ A.ground.Lifted T H F K

theorem valid_all : A.Valid A.allValid := by
  intro i H F K h
  have good : A.allValid H F K := by
    induction h with
    | base _ _ _ h => exact h
    | step H F K _ R c ih =>
      obtain ⟨T,hT,h⟩ := ih
      rw [A.ground.reindex_eq A.allValid T]
      exact ⟨T,hT,Ground.Lifted.step _ _ _ h R c⟩
  obtain ⟨T,hT,h⟩ := good
  exact hT _ _ _ h

def zero : ((A.levels 0).X → ℝ) → ((A.levels 0).X → ℝ) → Prop :=
  fun F K => (A.levels 0).μ[F | (A.levels 0).H] =ᵐ[(A.levels 0).μ] K

def tests : A.ground.Tests := A.ground.prescribed A.allValid A.zero
abbrev layout := A.ground.layout A.tests
abbrev axis := A.ground.axis A.tests

theorem valid_mem {T : A.ground.Tests} (hT : A.Valid T)
    {H : Field A.ground.diagram i} {F K} (h : T H F K) : A.layout.fixed H F K :=
  Or.inl (Ground.Lifted.base _ _ _ ⟨T,hT,Ground.Lifted.base _ _ _ h⟩)

theorem admissible_all : Admissible A.layout A.raw := by
  apply A.admissible
  intro n H F K h hi
  change A.ground.prescribed A.allValid A.zero H F K at h
  rcases h with h|⟨rfl,rfl,_,_,h⟩
  · exact A.valid_all H F K h hi
  · exact h

def start : Obj A.layout := ⟨A.raw,A.admissible_all⟩

theorem closed : A.axis.ClosedTests := A.ground.closed A.allValid A.zero

/-- A single genuine saturated ordered extension on which every legal
roll is itself an admissible extension. The retained row map is
`A.axis.retain B R c`. -/
theorem saturation :
    ∃ B : Obj A.layout, Nonempty (Map A.raw B.val) ∧ Saturated A.layout B ∧
      ∀ R c, Axis.Legal A.layout R c → Admissible A.layout (A.axis.rolled B R c) := by
  obtain ⟨B,h,sat⟩ := saturated A.layout A.start
  exact ⟨B,h,sat,fun R c => A.axis.admissible B R c sat A.closed⟩

end Data
end Dynamics.JointRotation.Join.Saturation.Inverse.Ordered
