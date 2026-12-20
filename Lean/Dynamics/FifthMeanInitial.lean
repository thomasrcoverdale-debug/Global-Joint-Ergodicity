import Dynamics.FifthMeanRetain
import Dynamics.FifthDistal

/-! # Both conditional product identities on the initial ordered levels -/
open MeasureTheory Filter Topology TopologicalSpace ProbabilityTheory Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Ordered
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

/-- No mixing, tower or parameter hypotheses are imposed on the arrays. -/
theorem Dist.both_products (hσ : Dist hu hc ρ u σ) (hτ : Dist hu hc ρ u τ)
    (hs : Minimal μ U ρ u s) {t : Finset (Slots ι)} (ht : t ⊂ s)
    (j₀ : Slots ι) (co : ∀ i j, Commute (U i) (U j))
    (i : ι) (S : Equiv.Perm K) (ct : ∀ z : ℤ, Continuous ⇑(S ^ z))
    (eq : ∀ (z : ℤ) x, code ((U i ^ z) x) = (S ^ z) (code x)) :
    BothProducts σ τ S t j₀ := by
  haveI := hσ.1
  haveI := hτ.1
  haveI : StandardBorelSpace (State ι K d) := array_standard
  haveI : StandardBorelSpace (State ι K (d+1)) := array_standard
  exact hσ.both_products_of_structure hτ hs ht j₀ co i S ct eq
    (weak_distalField (hτ.pres_state co i S ct eq))
    (canonical_tower (hσ.pres_state co i S ct eq))

/-- All radii in the observation model have a genuine permutation action. -/
def observationAction (U : ι → Equiv.Perm X) (R : ℝ) :
    group U →* Equiv.Perm (Model U R) where
  toFun g :=
    { toFun := shift g
      invFun := shift g⁻¹
      left_inv := fun y => by rw [← shift_mul,inv_mul_cancel]; funext i h; simp [shift]
      right_inv := fun y => by rw [← shift_mul,mul_inv_cancel]; funext i h; simp [shift] }
  map_one' := by ext y i g; simp [shift]
  map_mul' g h := Equiv.ext (fun y => shift_mul g h y)

def modelTime (U : ι → Equiv.Perm X) (R : ℝ) (i : ι) :=
  observationAction U R (generator U i)

omit [Fintype ι] [MeasurableSpace X] in
theorem modelTime_cont (U : ι → Equiv.Perm X) (R : ℝ) (i : ι) (z : ℤ) :
    Continuous ⇑(modelTime U R i ^ z) := by
  rw [modelTime, ← map_zpow]
  exact shift_cont _

omit [Fintype ι] [MeasurableSpace X] in
theorem modelTime_eq {R : ℝ} {f : Tests ι X} (b : ∀ j x, ‖f j x‖ ≤ R)
    (U : ι → Equiv.Perm X) (i : ι) (z : ℤ) (x : X) :
    encode U b ((U i ^ z) x) = (modelTime U R i ^ z) (encode U b x) := by
  rw [modelTime, ← map_zpow]
  change _ = shift (generator U i ^ z) (encode U b x)
  rw [← enc_shift, Subgroup.coe_zpow]
  rfl

end Dynamics.JointRotation.Join.Ordered
