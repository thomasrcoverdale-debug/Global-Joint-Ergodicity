import Dynamics.EightFamiliesWeights
import Dynamics.EightSeqStandard
import Dynamics.JKucaAdditional

/-! # Three families, with explicit scalar obligations
The predicates below separate published input on rotations from its consequences
for commuting ergodic systems. The scalar statements are hypotheses.
All limits here use indices from 1 to N, including in Family I. -/
open Filter Finset Topology Polynomial
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Sequences
open Kuca
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 1600

def familyI {s : ℕ} (b : Fin s → ℝ) (i : Fin s) (n : ℕ) : ℤ :=
  ⌊(n:ℝ) ^ ((Real.log (n:ℝ)) ^ b i)⌋

def familyII {s : ℕ} (p : Fin s → ℤ[X]) (i : Fin s) (n : ℕ) : ℤ :=
  ⌊(((p i).map (algebraMap ℤ ℚ)).map (algebraMap ℚ ℝ)).eval (n:ℝ) * Real.sin n⌋

def familyIII (s k : ℕ) (i : Fin s) (n : ℕ) : ℤ :=
  ⌊(n:ℝ)^k * Real.sin (((i.val+1:ℕ):ℝ) * n)⌋

inductive Family {s : ℕ} : (Fin s → ℕ → ℤ) → Prop where
  | I (b : Fin s → ℝ) (strict : StrictMono b) (hb : ∀ i, 0 < b i ∧ b i < 1/2) :
      Family (familyI b)
  | II (p : Fin s → ℤ[X])
      (li : LinearIndependent ℚ (fun i : Option (Fin s) =>
        i.elim 1 (fun j => (p j).map (algebraMap ℤ ℚ)))) : Family (familyII p)
  | III (k : ℕ) (hk : 0 < k) : Family (familyIII s k)

def FamilyRotationTests : Prop :=
  ∀ s (a : Fin s → ℕ → ℤ), Family a → CyclicTests a

theorem three_families_iff :
    (∀ s (a : Fin s → ℕ → ℤ), Family a → Both a) ↔ FamilyRotationTests := by
  unfold FamilyRotationTests
  simp only [both_iff,cyclic_iff]

theorem three_families_of_single
    (h : ∀ s (a : Fin s → ℕ → ℤ), Family a → StandardSingleMap a)
    {s : ℕ} {a : Fin s → ℕ → ℤ} (ha : Family a) : Both a :=
  (both_iff a).mpr ((single_standard a).mp (h s a ha))

/-- Transfer from the indexing of the polynomial approximation argument
to the positive indices in the manuscript. -/
theorem shift_cancellation {ι : Type} [Fintype ι] {F : ι → ℕ → ℝ}
    (h : Cancels (empirical (times F))) : Fourier (fun i n => ⌊F i n⌋) := by
  intro θ ne
  let y : ℕ → ℂ := fun n => ∏ i, (θ i : ℂ)^⌊F i n⌋
  have old : Tendsto (fun N => mean N y) atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    refine (h θ ne).congr' (Eventually.of_forall fun N => ?_)
    exact empirical_mean (times F) N (fun t => ∏ i, (θ i : ℂ)^t i)
  have diff := mean_translate (L:=id) tendsto_id (x:=fun _ => y)
    (by intro m n; simp [y,norm_prod]) 1
  simpa only [id_eq,sub_add_cancel,zero_add] using diff.add old

theorem familyI_real {s : ℕ} (b : Fin s → ℝ)
    (h : RealCancellation (fun i n => (n:ℝ) ^ ((Real.log (n:ℝ)) ^ b i))) :
    Both (familyI b) :=
  (both_iff _).mpr (shift_cancellation h.cancels)

theorem familyII_derivative {s : ℕ} (p : Fin s → ℤ[X])
    (li : LinearIndependent ℚ (fun i : Option (Fin s) =>
      i.elim 1 (fun j => (p j).map (algebraMap ℤ ℚ))))
    (est : ∀ q : ℝ[X], 0 < q.natDegree →
      Nonempty (HarmonicData (fun n => q.eval (n:ℝ) * Real.sin n))) :
    Both (familyII p) := by
  let r (i : Fin s) := (p i).map (algebraMap ℤ ℚ)
  have bound (i : Fin s) : (r i).natDegree ≤ ∑ j, (r j).natDegree :=
    single_le_sum (f := fun j => (r j).natDegree) (fun _ _ => Nat.zero_le _) (mem_univ i)
  apply (both_iff (familyII p)).mpr
  exact shift_cancellation (sineII_deriv r li _ bound est)

theorem familyIII_derivative (s k : ℕ) (hk : 0 < k)
    (est : ∀ t : Fin s → ℝ, t ≠ 0 → Nonempty (HarmonicData (fun n =>
      (n:ℝ)^k * ∑ i, t i * Real.sin (((i.val+1:ℕ):ℝ) * n)))) :
    Both (familyIII s k) := by
  have hi : Function.Injective (fun i : Fin s => i.val+1) :=
    fun _ _ h => Fin.ext (Nat.succ.inj h)
  apply (both_iff (familyIII s k)).mpr
  exact shift_cancellation (sineIII_deriv k hk _ (fun _ => Nat.succ_pos _) hi est)

end Dynamics.JointRotation.Sequences
