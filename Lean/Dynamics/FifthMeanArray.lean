import Dynamics.FifthMaximalPull

/-! # Distal parameters for ordered graph arrays

Simultaneous time translation fixes the global label, acts on every
entry, and commutes with taking an arbitrary frozen face. In particular,
the canonical distal fields contain all labels and all lower face fields.
-/
open MeasureTheory Filter Topology TopologicalSpace ProbabilityTheory Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Ordered
open Saturation Saturation.Inverse Saturation.Inverse.Relative

set_option maxHeartbeats 1000000

variable {ι K X : Type} [MeasurableSpace K] {d : ℕ}

def stateAction (ι : Type) (d : ℕ) : Equiv.Perm K →* Equiv.Perm (State ι K d) where
  toFun S :=
    { toFun := Prod.map id (diagonal S)
      invFun := Prod.map id (diagonal ⇑S⁻¹)
      left_inv := by
        intro x
        refine Prod.ext rfl ?_
        funext w
        exact S.symm_apply_apply (x.2 w)
      right_inv := by
        intro x
        refine Prod.ext rfl ?_
        funext w
        exact S.apply_symm_apply (x.2 w) }
  map_one' := rfl
  map_mul' _ _ := rfl

theorem stateAction_time (S : Equiv.Perm K) :
    (fun n : ℕ => (stateAction ι d S)^[n]) =
      timeOn (ι := ι) (d := d) (fun n => ⇑(S ^ (n:ℤ))) := by
  funext n
  unfold timeOn
  simp only [← Equiv.Perm.coe_pow, ← map_pow, zpow_natCast]
  rfl

variable [Fintype ι] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ}
  [TopologicalSpace K] [BorelSpace K] [CompactSpace K]
  [MetrizableSpace K] [SecondCountableTopology K] {code : X → K}
  {u : Ultrafilter ℕ} {s : Finset (Slots ι)} {m : ℕ}

attribute [local instance high] labelMeas labelBorel labelCompact labelMetric

variable {hu : ∀ i, Pres μ (U i)} {hc : Measurable code}
    {σ : Measure (Label ι K d)} {τ : Measure (Label ι K m)}

theorem Dist.pres_state (hσ : Dist hu hc ρ u σ) (co : ∀ i j, Commute (U i) (U j))
    (i : ι) (S : Equiv.Perm K) (ct : ∀ z : ℤ, Continuous ⇑(S ^ z))
    (eq : ∀ (z : ℤ) x, code ((U i ^ z) x) = (S ^ z) (code x)) :
    Pres (initial σ) (stateAction ι d S) := by
  intro z
  rw [← map_zpow]
  exact hσ.invariant co i z ⇑(S ^ z) (ct z) (eq z)

/-- The parameter field used at every level, including level zero. -/
def parameters (σ : Measure (Label ι K d)) (S : Equiv.Perm K) :
    MeasurableSpace (State ι K d) :=
  distalField (initial σ) (stateAction ι d S)

theorem parameters_globals (σ : Measure (Label ι K d)) [IsProbabilityMeasure σ]
    (S : Equiv.Perm K) :
    globals _ _ ≤ parameters σ S := by
  let H : MeasurableSpace (State ι K d) := globals _ _
  have hg : H ≤ stateField (ι := ι) (K := K) d := globals_le
  have stable : InvariantTop (stateAction ι d S) H := by
    intro z
    rw [← map_zpow]
    rintro _ ⟨s,hs,rfl⟩
    exact ⟨s,hs,rfl⟩
  apply Tower.le_distalField _ stable
  apply Tower.step Tower.base bot_le hg
  rintro _ ⟨s,hs,rfl⟩ ε he
  let E := (Prod.fst : State ι K d → Label ι K d) ⁻¹' s
  have hm : MeasurableSet[stateField (ι := ι) (K := K) d] E := measurable_fst hs
  refine ⟨1,fun _ => E.indicator (fun _ => (1:ℝ)),fun _ _ _ => 1,
    fun _ => (memLp_const _).indicator hm,
    fun _ _ => stronglyMeasurable_const,fun _ _ => Eventually.of_forall (fun _ => norm_one.le),
    fun n => ?_⟩
  simp only [← Equiv.Perm.coe_pow, ← map_pow]
  have e (x : State ι K d) : (stateAction ι d (S ^ n)) x ∈ E ↔ x ∈ E := Iff.rfl
  change (∫ x, ‖E.indicator (fun _ => (1:ℝ)) (stateAction ι d (S ^ n) x) -
    ∑ _j : Fin 1, (1:ℝ) * E.indicator (fun _ => (1:ℝ)) x‖ ∂initial σ) ≤ ε
  simpa only [Set.indicator, e, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    one_smul, one_mul, sub_self, norm_zero, integral_zero] using he.le

/-- Compatibility for every face, including those formed by fixing an
interior axis. -/
theorem Dist.parameters_face (hσ : Dist hu hc ρ u σ) (hτ : Dist hu hc ρ u τ)
    (hl : ∀ k, Law (ρ k)) (co : ∀ i j, Commute (U i) (U j))
    (i : ι) (S : Equiv.Perm K) (ct : ∀ z : ℤ, Continuous ⇑(S ^ z))
    (eq : ∀ (z : ℤ) x, code ((U i ^ z) x) = (S ^ z) (code x))
    (e : Mask m d) (z w : Fin d → Slots ι) :
    (parameters τ S).comap (Prod.map (e.project z) (e.restrict w)) ≤ parameters σ S :=
  distalField_comap_le (hσ.fixed_face hτ hl co e z w) (hτ.pres_state co i S ct eq)
    (fun _ => rfl)

theorem array_standard : StandardBorelSpace (State ι K d) := by
  letI : MetricSpace K := metrizableSpaceMetric K
  haveI : BorelSpace (Cube ι K d) := inferInstance
  haveI : BorelSpace (Label ι K d) := labelBorel
  haveI : PolishSpace (Cube ι K d) := inferInstance
  haveI : PolishSpace (Label ι K d) := inferInstance
  haveI : StandardBorelSpace (Cube ι K d) := inferInstance
  haveI : StandardBorelSpace (Label ι K d) := inferInstance
  infer_instance

/-- Although one generator defines the distal field, every commuting
coded action preserving the level law acts measurably on it. -/
theorem parameters_stable (σ : Measure (Label ι K d))
    {S T : Equiv.Perm K} (hs : Pres (initial σ) (stateAction ι d S))
    (ht : Pres (initial σ) (stateAction ι d T)) (co : Commute S T) :
    InvariantTop (stateAction ι d T) (parameters σ S) := by
  intro z
  rw [measurable_iff_comap_le]
  have e := ((co.map (stateAction ι d)).zpow_right z).symm
  exact distalField_comap_le (T := stateAction ι d S) (ht z) hs (fun x =>
    congrArg (fun g : Equiv.Perm (State ι K d) => g x) e.eq)

/-- Both conditional products of (9), using the same plane fields in
both statements. -/
def BothProducts (σ : Measure (Label ι K (d+1))) (τ : Measure (Label ι K d))
    (S : Equiv.Perm K) (t : Finset (Slots ι)) (j₀ : Slots ι) : Prop :=
  let P := (globals _ _).comap (planes (K := K) (d := d) t j₀)
  let R := fun j : t => (stateField (ι := ι) (K := K) d).comap (plane j₀ j.val)
  ProductLaw (initial σ) P R (fun _ => P) ∧
  ProductLaw (initial σ) (parameters σ S) R
    (fun j : t => (parameters τ S).comap (plane j₀ j.val))

theorem Dist.both_products_of_structure
    {α : Measure (Label ι K (d+1))} (hα : Dist hu hc ρ u α) (hσ : Dist hu hc ρ u σ)
    (hs : Minimal μ U ρ u s) {t : Finset (Slots ι)} (ht : t ⊂ s)
    (j₀ : Slots ι) (co : ∀ i j, Commute (U i) (U j))
    (i : ι) (S : Equiv.Perm K) (ct : ∀ z : ℤ, Continuous ⇑(S ^ z))
    (eq : ∀ (z : ℤ) x, code ((U i ^ z) x) = (S ^ z) (code x))
    (weak : WeakOver (initial σ) (fun n => (stateAction ι d S)^[n])
      (stateField (ι := ι) (K := K) d) (parameters σ S))
    (tower : Tower (initial α) (fun n => (stateAction ι (d+1) S)^[n]) ⊥ (parameters α S)) :
    BothProducts α σ S t j₀ := by
  haveI := hσ.1
  rw [stateAction_time] at weak tower
  constructor
  · have law := hα.proper_product hσ hs ht j₀
    simp only [singleField, MeasurableSpace.comap_comp] at law
    exact law
  · exact hα.initial_parameters hσ hs ht j₀ co i (fun n => ⇑(S ^ (n:ℤ)))
      (fun n => ct n) (fun n => eq n) (parameters_globals σ S)
      (distalField_le _ _) (fun j => distalField_comap_le (T := stateAction ι (d+1) S)
        (hα.plane_pres hσ hs ht j₀ j) (hσ.pres_state co i S ct eq) (fun _ => rfl)) weak tower

end Dynamics.JointRotation.Join.Ordered
