import Dynamics.FifthMeanLaws
import Dynamics.AdvanceBridge

/-! # Retained coordinates and the minimal-obstruction endpoint -/
open MeasureTheory Filter Topology TopologicalSpace ProbabilityTheory Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Ordered.Retained
open Saturation Saturation.Inverse Saturation.Inverse.Relative
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 1024

variable {ι X K : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X}
  [IsProbabilityMeasure μ] {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ}
  [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K] [CompactSpace K]
  [MetrizableSpace K] [SecondCountableTopology K] {code : X → K}
  {u : Ultrafilter ℕ} {s : Finset (Slots ι)} {d m : ℕ}

attribute [local instance high] labelMeas labelBorel labelCompact labelMetric

variable {hu : ∀ i, Pres μ (U i)} {hc : Measurable code}
    {σ : Measure (Label ι K d)} {τ : Measure (Label ι K m)}

/-- The retained vertices together with the global label generate the
entire state sigma algebra. -/
theorem generated (s : Finset (Slots ι)) (d : ℕ) :
    field s K d = globals _ _ ⊔ ⨆ w : Fin d → s,
      MeasurableSpace.comap (fun x : Space s K d => x.2 w) inferInstance := by
  refine le_antisymm ?_ (sup_le globals_le (iSup_le fun w =>
    ((measurable_pi_apply w).comp measurable_snd).comap_le))
  let R := fun w : Fin d → s =>
    MeasurableSpace.comap (fun x : Space s K d => x.2 w) inferInstance
  let H := globals _ _ ⊔ ⨆ w, R w
  have h₁ : Measurable[H] (Prod.fst : Space s K d → Label ι K d) :=
    Measurable.of_comap_le le_sup_left
  have h₂ : Measurable[H] (Prod.snd : Space s K d → ((Fin d → s) → K)) :=
    measurable_pi_lambda _ (fun w => Measurable.of_comap_le ((le_iSup R w).trans le_sup_right))
  exact fun t ht => (h₁.prodMk h₂) ht

omit [Fintype ι] in
theorem insert_val (e : Mask m d) (w : Fin d → s) (v : Fin m → s) :
    Subtype.val ∘ e.insert w v = e.insert (Subtype.val ∘ w) (Subtype.val ∘ v) := by
  induction e with
  | nil => exact Subsingleton.elim _ _
  | keep e ih =>
    rw [Mask.insert,Mask.insert,Fin.comp_snoc,ih]
    rfl
  | skip e ih =>
    rw [Mask.insert,Mask.insert,Fin.comp_snoc,ih]
    rfl

def face (e : Mask m d) (z : Fin d → Slots ι) (w : Fin d → s) (x : Space s K d) :
    Space s K m := (e.project z x.1, fun v => x.2 (e.insert w v))

omit [CompactSpace K] [MetrizableSpace K] in
theorem face_meas (e : Mask m d) (z : Fin d → Slots ι) (w : Fin d → s) :
    Measurable (face (K := K) e z w) :=
  ((e.project_cont z).measurable.comp measurable_fst).prodMk
    (measurable_pi_lambda _ fun v => (measurable_pi_apply (e.insert w v)).comp measurable_snd)

theorem face_pres (hσ : Dist hu hc ρ u σ) (hτ : Dist hu hc ρ u τ)
    (hl : ∀ n, Law (ρ n)) (co : ∀ i j, Commute (U i) (U j))
    (e : Mask m d) (z : Fin d → Slots ι) (w : Fin d → s) :
    MeasurePreserving (face e z w) (law s σ) (law s τ) := by
  refine descend (cut_pres s σ) (cut_pres s τ)
    (hσ.fixed_face hτ hl co e z (Subtype.val ∘ w)) (face_meas e z w) ?_
  funext x
  exact Prod.ext rfl (funext fun v => congrArg x.2 (insert_val e w v))

theorem param_face (hσ : Dist hu hc ρ u σ) (hτ : Dist hu hc ρ u τ)
    (hl : ∀ n, Law (ρ n)) (co : ∀ i j, Commute (U i) (U j))
    (i : ι) (S : Equiv.Perm K) (ct : ∀ z : ℤ, Continuous ⇑(S ^ z))
    (eq : ∀ (z : ℤ) x, code ((U i ^ z) x) = (S ^ z) (code x))
    (e : Mask m d) (z : Fin d → Slots ι) (w : Fin d → s) :
    (param s τ S).comap (face e z w) ≤ param s σ S :=
  distalField_comap_le (face_pres hσ hτ hl co e z w) (pres hτ s co i S ct eq) (fun _ => rfl)

theorem param_stable (s : Finset (Slots ι)) (σ : Measure (Label ι K d))
    {S T : Equiv.Perm K} (hs : Pres (law s σ) (action s d S))
    (ht : Pres (law s σ) (action s d T)) (co : Commute S T) :
    InvariantTop (action s d T) (param s σ S) := by
  intro z
  rw [measurable_iff_comap_le]
  have e := ((co.map (action s d)).zpow_right z).symm
  exact distalField_comap_le (T := action s d S) (ht z) hs (fun x =>
    congrArg (fun g : Equiv.Perm (Space s K d) => g x) e.eq)

end Dynamics.JointRotation.Join.Ordered.Retained

namespace Dynamics.JointRotation.Join.Obstruction
open Ordered
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 1024
attribute [local instance high] Ordered.labelMeas Ordered.labelBorel Ordered.labelCompact Ordered.labelMetric

variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ}

/-- The same sequence of ordered distributions supplies (9) for all
levels, all generators and all proper families of retained slots. -/
theorem retained_products (o : Obstruction μ U ρ) (hl : ∀ n, Law (ρ n))
    (co : ∀ i j, Commute (U i) (U j)) :
    letI : CompactSpace (Metric.closedBall (0:ℂ) o.R) :=
      isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    ∃ σ : ∀ n, Measure (Label ι (Model U o.R) n),
      (∀ n, Dist o.hu o.hc ρ o.u (σ n)) ∧
      ∀ (d : ℕ) (i : ι), Retained.Products o.s (σ (d+1)) (σ d) (modelTime U o.R i) o.i := by
  letI : CompactSpace (Metric.closedBall (0:ℂ) o.R) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  obtain ⟨σ,hσ⟩ := distributions o.hu o.hc hl o.u
  exact ⟨σ,hσ,fun d i => Retained.products (hσ (d+1)) (hσ d) o.minimal o.i co i _
    (modelTime_cont U o.R i) (modelTime_eq o.hb U i)⟩

end Dynamics.JointRotation.Join.Obstruction
