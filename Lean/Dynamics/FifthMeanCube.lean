import Dynamics.FifthMeanInitial

/-! # The array on retained words with the full global label

The observed points in a minimal failure range over the retained words.
The map to this array preserves the entire global label. We take its
pushforward law and construct the canonical distal field again on this
smaller state space, so no parameter has to recover a discarded vertex.
-/
open MeasureTheory Filter Topology TopologicalSpace ProbabilityTheory Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Ordered.Retained
open Saturation Saturation.Inverse Saturation.Inverse.Relative
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 1024

theorem descend {A B C D : Type} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D]
    {a : Measure A} {b : Measure B} {c : Measure C} {d : Measure D}
    {p : A → C} {q : B → D} {f : A → B} {g : C → D}
    (hp : MeasurePreserving p a c) (hq : MeasurePreserving q b d)
    (hf : MeasurePreserving f a b) (hg : Measurable g) (eq : g ∘ p = q ∘ f) :
    MeasurePreserving g c d := by
  refine ⟨hg,?_⟩
  rw [← hp.map_eq, Measure.map_map hg hp.measurable,eq]
  exact (hq.comp hf).map_eq

variable {ι X K : Type} [MeasurableSpace K] {s : Finset (Slots ι)} {d : ℕ}

abbrev Space (s : Finset (Slots ι)) (K : Type) [MeasurableSpace K] (n : ℕ) :=
  Label ι K n × ((Fin n → s) → K)

def cut (s : Finset (Slots ι)) (x : State ι K d) : Space s K d :=
  (x.1,fun w => x.2 (Subtype.val ∘ w))

def action (s : Finset (Slots ι)) (n : ℕ) : Equiv.Perm K →* Equiv.Perm (Space s K n) where
  toFun S :=
    { toFun := fun x => (x.1,fun w => S (x.2 w))
      invFun := fun x => (x.1,fun w => S⁻¹ (x.2 w))
      left_inv := fun x => Prod.ext rfl (funext fun w => S.symm_apply_apply (x.2 w))
      right_inv := fun x => Prod.ext rfl (funext fun w => S.apply_symm_apply (x.2 w)) }
  map_one' := rfl
  map_mul' _ _ := rfl

variable [Fintype ι] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ}
  [TopologicalSpace K] [BorelSpace K] [CompactSpace K]
  [MetrizableSpace K] [SecondCountableTopology K] {code : X → K}
  {u : Ultrafilter ℕ} {m : ℕ}

attribute [local instance high] labelMeas labelBorel labelCompact labelMetric

abbrev field (s : Finset (Slots ι)) (K : Type) [TopologicalSpace K] [MeasurableSpace K]
    [BorelSpace K] [CompactSpace K] [MetrizableSpace K] [SecondCountableTopology K] (n : ℕ) :
    MeasurableSpace (Space s K n) := inferInstance

theorem standard : StandardBorelSpace (Space s K d) := by
  letI : MetricSpace K := metrizableSpaceMetric K
  haveI : PolishSpace (Label ι K d) := inferInstance
  haveI : StandardBorelSpace (Label ι K d) := inferInstance
  haveI : StandardBorelSpace ((Fin d → s) → K) := inferInstance
  infer_instance

def law (s : Finset (Slots ι)) (σ : Measure (Label ι K d)) : Measure (Space s K d) :=
  (initial σ).map (cut s)

omit [CompactSpace K] [MetrizableSpace K] in
theorem cut_meas (s : Finset (Slots ι)) : Measurable (cut (K := K) (d := d) s) :=
  measurable_fst.prodMk (measurable_pi_lambda _ fun w =>
    (measurable_pi_apply (Subtype.val ∘ w)).comp measurable_snd)

theorem cut_pres (s : Finset (Slots ι)) (σ : Measure (Label ι K d)) :
    MeasurePreserving (cut s) (initial σ) (law s σ) := ⟨cut_meas s,rfl⟩

instance (σ : Measure (Label ι K d)) [IsProbabilityMeasure σ] :
    IsProbabilityMeasure (law s σ) :=
  isProbabilityMeasure_map (cut_meas s).aemeasurable

def plane (j₀ : Slots ι) (j : s) (x : Space s K (d+1)) : Space s K d :=
  (drop j₀ x.1, fun w => x.2 (Fin.snoc w j))

omit [CompactSpace K] [MetrizableSpace K] in
theorem plane_meas (j₀ : Slots ι) (j : s) :
    Measurable (plane (K := K) (d := d) j₀ j) :=
  ((drop_cont j₀).measurable.comp measurable_fst).prodMk
    (measurable_pi_lambda _ fun w => (measurable_pi_apply (Fin.snoc w j : Fin (d+1) → s)).comp measurable_snd)

omit [CompactSpace K] [MetrizableSpace K] in
theorem cut_plane (j₀ : Slots ι) (j : s) :
    plane (K := K) (d := d) j₀ j ∘ cut s = cut s ∘ Join.Ordered.plane j₀ j.val := by
  funext x
  refine Prod.ext rfl ?_
  funext w
  exact congrArg x.2 (Fin.comp_snoc Subtype.val w j)

def param (s : Finset (Slots ι)) (σ : Measure (Label ι K d)) (S : Equiv.Perm K) :
    MeasurableSpace (Space s K d) :=
  distalField (law s σ) (action s d S)

def base (s : Finset (Slots ι)) (j₀ : Slots ι) : MeasurableSpace (Space s K (d+1)) :=
  MeasurableSpace.comap (fun x => drop (K := K) (d := d) j₀ x.1) inferInstance

theorem globals_param (s : Finset (Slots ι)) (σ : Measure (Label ι K d)) [IsProbabilityMeasure σ]
    (S : Equiv.Perm K) : globals _ _ ≤ param s σ S := by
  have stable : InvariantTop (action s d S) (globals _ _) := by
    intro z
    rw [← map_zpow]
    rintro _ ⟨t,ht,rfl⟩
    exact ⟨t,ht,rfl⟩
  apply Tower.le_distalField _ stable
  apply Tower.step Tower.base bot_le globals_le
  rintro _ ⟨t,ht,rfl⟩ ε he
  let E := (Prod.fst : Space s K d → Label ι K d) ⁻¹' t
  have hm : MeasurableSet E := measurable_fst ht
  refine ⟨1,fun _ => E.indicator (fun _ => (1:ℝ)),fun _ _ _ => 1,
    fun _ => (memLp_const _).indicator hm,
    fun _ _ => stronglyMeasurable_const,fun _ _ => Eventually.of_forall (fun _ => norm_one.le),
    fun n => ?_⟩
  simp only [← Equiv.Perm.coe_pow, ← map_pow]
  have e (x : Space s K d) : (action s d (S ^ n)) x ∈ E ↔ x ∈ E := Iff.rfl
  change (∫ x, ‖E.indicator (fun _ => (1:ℝ)) (action s d (S ^ n) x) -
    ∑ _j : Fin 1, (1:ℝ) * E.indicator (fun _ => (1:ℝ)) x‖ ∂law s σ) ≤ ε
  simpa only [Set.indicator, e, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    one_smul, one_mul, sub_self, norm_zero, integral_zero] using he.le

variable {hu : ∀ i, Pres μ (U i)} {hc : Measurable code}
    {σ : Measure (Label ι K (d+1))} {τ : Measure (Label ι K d)}

theorem pres (hτ : Dist hu hc ρ u τ) (s : Finset (Slots ι))
    (co : ∀ i j, Commute (U i) (U j))
    (i : ι) (S : Equiv.Perm K) (ct : ∀ z : ℤ, Continuous ⇑(S ^ z))
    (eq : ∀ (z : ℤ) x, code ((U i ^ z) x) = (S ^ z) (code x)) :
    Pres (law s τ) (action s d S) := by
  intro z
  rw [← map_zpow]
  have h := hτ.pres_state co i S ct eq z
  rw [← map_zpow] at h
  refine descend (cut_pres s τ) (cut_pres s τ) h ?_ rfl
  exact measurable_fst.prodMk (measurable_pi_lambda _ fun w =>
    (ct z).measurable.comp ((measurable_pi_apply w).comp measurable_snd))

theorem plane_pres (hσ : Dist hu hc ρ u σ) (hτ : Dist hu hc ρ u τ)
    (hs : Minimal μ U ρ u s) (j₀ : Slots ι) (j : s) :
    MeasurePreserving (plane j₀ j) (law s σ) (law s τ) := by
  have sub : ({j.val} : Finset (Slots ι)) ⊂ s := by
    refine ⟨singleton_subset_iff.mpr j.property,fun h => ?_⟩
    have hle := card_le_card h
    have hc := hs.2.1
    rw [card_singleton] at hle
    omega
  exact descend (cut_pres s σ) (cut_pres s τ)
    (hσ.plane_pres hτ hs sub j₀ ⟨j.val,mem_singleton_self _⟩) (plane_meas j₀ j) (cut_plane j₀ j)

end Dynamics.JointRotation.Join.Ordered.Retained
