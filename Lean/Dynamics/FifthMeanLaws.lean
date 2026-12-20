import Dynamics.FifthMeanCube

/-! # Conditional product laws on the retained array -/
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
  {u : Ultrafilter ℕ} {s : Finset (Slots ι)} {d : ℕ}

attribute [local instance high] labelMeas labelBorel labelCompact labelMetric

variable {hu : ∀ i, Pres μ (U i)} {hc : Measurable code}
    {σ : Measure (Label ι K (d+1))} {τ : Measure (Label ι K d)}

theorem base_le (j₀ : Slots ι) : base s j₀ ≤ field s K (d+1) :=
  ((drop_cont j₀).measurable.comp measurable_fst).comap_le

omit [CompactSpace K] [MetrizableSpace K] in
theorem base_eq (j₀ : Slots ι) (j : s) : base s j₀ =
    (globals _ _).comap (plane (K := K) (d := d) j₀ j) := by
  rw [globals,MeasurableSpace.comap_comp]
  rfl

omit [CompactSpace K] [MetrizableSpace K] in
theorem prior_eq (s : Finset (Slots ι)) (j₀ : Slots ι) :
    (base (K := K) (d := d) s j₀).comap (cut s) = prior j₀ := by
  simp only [base,prior,globals,MeasurableSpace.comap_comp]
  rfl

def family (s : Finset (Slots ι)) (K : Type) [TopologicalSpace K] [MeasurableSpace K]
    [BorelSpace K] [CompactSpace K] [MetrizableSpace K] [SecondCountableTopology K]
    (d : ℕ) (j₀ : Slots ι) (J : Finset s) (j : J) : MeasurableSpace (Space s K (d+1)) :=
  (field s K d).comap (plane j₀ j.val)

def Products (s : Finset (Slots ι)) (σ : Measure (Label ι K (d+1)))
    (τ : Measure (Label ι K d)) (S : Equiv.Perm K) (j₀ : Slots ι) : Prop :=
  ∀ J : Finset s, (∃ j, j ∉ J) →
    ProductLaw (law s σ) (base s j₀) (family s K d j₀ J) (fun _ => base s j₀) ∧
    ProductLaw (law s σ) (param s σ S) (family s K d j₀ J)
      (fun j => (param s τ S).comap (plane j₀ j.val))

/-- Erasing irrelevant vertex coordinates retains the first conditional
product, because the entire earlier global remains observable. -/
theorem lower [IsProbabilityMeasure σ] {S : Equiv.Perm K} {j₀ : Slots ι}
    {J : Finset s} (h : OnPlanes σ τ S (fun j : J => j.val.val) j₀) :
    ProductLaw (law s σ) (base s j₀) (family s K d j₀ J) (fun _ => base s j₀) := by
  refine ProductLaw.descend (R := family s K d j₀ J) (Q := fun _ => base s j₀) (cut_pres s σ) (base_le j₀)
    (fun j => (plane_meas j₀ j.val).comap_le) (fun _ => base_le j₀) ?_
  simp only [prior_eq]
  intro F hm hb
  refine h.1 F (fun j => (hm j).mono ?_) hb
  simp only [family, MeasurableSpace.comap_comp, cut_plane]
  rw [← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (cut_meas s).comap_le

/-- Both laws for every proper subset of the minimal slot type. The
second law is obtained directly on the retained state space. -/
theorem products (hσ : Dist hu hc ρ u σ) (hτ : Dist hu hc ρ u τ)
    (hs : Minimal μ U ρ u s) (j₀ : Slots ι) (co : ∀ i j, Commute (U i) (U j))
    (i : ι) (S : Equiv.Perm K) (ct : ∀ z : ℤ, Continuous ⇑(S ^ z))
    (eq : ∀ (z : ℤ) x, code ((U i ^ z) x) = (S ^ z) (code x)) :
    Products s σ τ S j₀ := by
  haveI := hσ.1
  haveI := hτ.1
  haveI : StandardBorelSpace (Space s K d) := standard
  haveI : StandardBorelSpace (Space s K (d+1)) := standard
  have h₁ := pres hσ s co i S ct eq
  have h₀ := pres hτ s co i S ct eq
  have up (n : ℕ) : MeasurePreserving ((action s (d+1) S)^[n]) (law s σ) (law s σ) := by
    simpa only [zpow_natCast,Equiv.Perm.coe_pow] using h₁ (n:ℤ)
  have lo (n : ℕ) : MeasurePreserving ((action s d S)^[n]) (law s τ) (law s τ) := by
    simpa only [zpow_natCast,Equiv.Perm.coe_pow] using h₀ (n:ℤ)
  intro J proper
  have first := lower (BothProducts.subfamily (fun _ ht =>
    hσ.both_products hτ hs ht j₀ co i S ct eq) J proper)
  refine ⟨first,?_⟩
  have pm (j : J) := plane_pres hσ hτ hs j₀ j.val
  have equiv (j : J) (n : ℕ) :
      plane j₀ j.val ∘ (action s (d+1) S)^[n] =
        (action s d S)^[n] ∘ plane j₀ j.val := by
    rw [← Equiv.Perm.coe_pow, ← Equiv.Perm.coe_pow, ← map_pow, ← map_pow]
    rfl
  have sub : param s τ S ≤ field s K d := distalField_le _ _
  refine first.parameters up (base_le j₀) (fun j => (pm j).measurable.comap_le)
    (fun j => ?_) (fun j => MeasurableSpace.comap_mono sub)
    (fun j => stable_comap (fun n => (lo n).measurable) (equiv j))
    (fun j => (weak_distalField h₀).pull sub (pm j) lo (equiv j))
    (fun j => distalField_comap_le (T := action s (d+1) S) (pm j) h₀ (fun _ => rfl))
    bot_le (canonical_tower h₁)
  rw [base_eq j₀ j.val]
  exact MeasurableSpace.comap_mono (globals_param s τ S)

end Dynamics.JointRotation.Join.Ordered.Retained
