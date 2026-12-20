import Dynamics.FifthFamily
import Dynamics.FifthKernelCode

/-! # Two alternatives on a single countably coded saturated family
Here exact lines are allowed to depend on the joint parameter. No
claim of a simultaneous local naming across independent draws is used. -/
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation.Join
open Plane Plane.Shared

variable {Q I Y : Type} [MeasurableSpace Q] [MeasurableSpace Y] [Fintype I]
  {π : Measure Q} {ξ : Kernel Q (I → Y)} [IsMarkovKernel ξ] {η : I → Kernel Q Y}
  [∀ i, IsMarkovKernel (η i)] {f : I → Y → ℂ}

def Detected (π : Measure Q) (ξ : Kernel Q (I → Y)) (η : I → Kernel Q Y)
    (f : I → Y → ℂ) (i : I) : Prop :=
  ∃ G : Q → I → Y → ℂ, (∀ j, Measurable (fun z : Q × Y => G z.1 j z.2)) ∧
    (∀ q, ExactProduct (ξ q) (G q)) ∧
    ∃ δ > (0 : ℝ), ∃ S : Set Q, MeasurableSet S ∧ 0 < π S ∧ ∀ q ∈ S,
      δ < ‖∫ y, ∏ j, f j (y j) ∂ξ q‖ ∧
      δ < ‖∫ x, f i x * conj (G q i x) ∂η i q‖

def Invisible (π : Measure Q) (ξ : Kernel Q (I → Y)) [IsMarkovKernel ξ]
    (η : I → Kernel Q Y) [∀ i, IsMarkovKernel (η i)]
    (f : I → Y → ℂ) (i : I) : Prop :=
  ∀ᵐ q ∂π, (∫ y, ∏ j, f j (y j) ∂ξ q) ≠ 0 →
    (∀ a, ExactProduct (ξ q) a → (∫ x, f i x * conj (a i x) ∂η i q) = 0) ∧
    ∃ v, slotActive (ξ q) (η i q) i v = v ∧ v ∉ lineSpan (slotExact (ξ q) (η i q) i)

theorem alternative_on_cells [StandardBorelSpace Y] [StandardBorelSpace Q]
    (hk : 3 ≤ Fintype.card I) (i : I) (hf : ∀ j, BM (f j))
    (reg : ∀ᵐ q ∂π, AllProper ξ η q) :
    Detected π ξ η f i ∨ Invisible π ξ η f i := by
  by_cases hit : ∃ᶠ q in ae π, (∫ y, ∏ j, f j (y j) ∂ξ q) ≠ 0 ∧
      ∃ a, ExactProduct (ξ q) a ∧ (∫ x, f i x * conj (a i x) ∂η i q) ≠ 0
  · left
    obtain ⟨W,mW,eW,cover⟩ := enumerate_exact hk reg
    have chosen : ∃ n, ∃ᶠ q in ae π, (∫ y, ∏ j, f j (y j) ∂ξ q) ≠ 0 ∧
        (∫ x, f i x * conj (W n q i x) ∂η i q) ≠ 0 := by
      by_contra bad
      have miss (n) : ∀ᵐ q ∂π, ¬ ((∫ y, ∏ j, f j (y j) ∂ξ q) ≠ 0 ∧
          (∫ x, f i x * conj (W n q i x) ∂η i q) ≠ 0) :=
        not_frequently.mp fun h => bad ⟨n,h⟩
      apply hit
      filter_upwards [cover,ae_all_iff.mpr miss] with q hc hm
      rintro ⟨nz,a,ha,na⟩
      obtain ⟨n,hn⟩ := hc a ha
      obtain ⟨z,_,ez⟩ := hn i
      have hz : (∫ x, f i x * conj (W n q i x) ∂η i q) = 0 :=
        not_ne_iff.mp fun h => hm n ⟨nz,h⟩
      apply na
      calc
        _ = ∫ x, conj z * (f i x * conj (W n q i x)) ∂η i q := by
          apply integral_congr_ae
          filter_upwards [ez] with x ex
          rw [ex,map_mul,mul_left_comm]
        _ = 0 := by rw [integral_const_mul,hz,mul_zero]
    obtain ⟨n,hG⟩ := chosen
    let G := W n
    have mG := mW n
    have eG (q) : ExactProduct (ξ q) (G q) := eW q n
    let H (q : Q) := ∫ y, ∏ j, f j (y j) ∂ξ q
    let C (q : Q) := ∫ x, f i x * conj (G q i x) ∂η i q
    have mh : Measurable (fun y : I → Y => ∏ j, f j (y j)) :=
      univ.measurable_prod fun j _ => (hf j).1.comp (measurable_pi_apply j)
    have mc : Measurable (fun z : Q × Y => f i z.2 * conj (G z.1 i z.2)) :=
      ((hf i).1.comp measurable_snd).mul (Complex.conjCLE.continuous.measurable.comp (mG i))
    have mH : Measurable H := (mh.stronglyMeasurable.integral_kernel (κ := ξ)).measurable
    have mC : Measurable C :=
      (mc.stronglyMeasurable.integral_kernel_prod_right' (κ := η i)).measurable
    let S (n : ℕ) := {q | 1 / ((n : ℝ) + 1) < min ‖H q‖ ‖C q‖}
    have ex : ∃ n, 0 < π (S n) := by
      by_contra! h
      have out (n) : ∀ᵐ q ∂π, q ∉ S n := by
        simpa [ae_iff] using nonpos_iff_eq_zero.mp (h n)
      apply hG
      filter_upwards [ae_all_iff.mpr out] with q hq hh
      obtain ⟨n,hn⟩ := exists_nat_one_div_lt
        (lt_min (norm_pos_iff.mpr hh.1) (norm_pos_iff.mpr hh.2))
      exact hq n hn
    obtain ⟨n,hn⟩ := ex
    exact ⟨G,mG,eG,1 / ((n : ℝ) + 1),by positivity,S n,
      measurableSet_lt measurable_const (mH.norm.min mC.norm),hn,fun _ h => lt_min_iff.mp h⟩

  · right
    filter_upwards [reg,not_frequently.mp hit] with q hq miss nz
    have orth (a) (ha : ExactProduct (ξ q) a) :
        (∫ x, f i x * conj (a i x) ∂η i q) = 0 :=
      not_ne_iff.mp fun ne => miss ⟨nz,a,ha,ne⟩
    refine ⟨orth,?_⟩
    by_contra no
    apply nz
    refine tensor_zero_of_zero_coefficients i hf (hq.1 i) (fun v hv => ?_) orth
    exact not_not.mp fun bad => no ⟨v,hv,bad⟩

end Dynamics.JointRotation.Join

