import Dynamics.JTorusBoxGrid
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

open Filter MeasureTheory Topology
open scoped BigOperators Classical Function
noncomputable section
namespace Dynamics.JointRotation

open Dynamics.Joint.Strip
variable {J ι G : Type} [Fintype J] [Fintype ι] [Group G] [Fintype G]

omit [Fintype J] in
/-- Every residue in a finite lattice quotient occurs with arbitrarily small
strip errors. In fact each fibre has dense vector of errors. -/
theorem dense_quotient_error (c : Coordinates J) (q : Grid c →* G) (v : Grid c)
    (z : ∀ j, c.I j → ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∃ w : Grid c, q w = q v ∧ ∀ j,
      ‖stripMap (c.θ j) (Multiplicative.toAdd w j) - z j‖ < δ := by
  let M := Fintype.card G
  have hM : (0:ℝ) < M := by exact_mod_cast (show 0 < M from Fintype.card_pos)
  let y (j : J) := ((M:ℝ)⁻¹) • (z j - stripMap (c.θ j) (Multiplicative.toAdd v j))
  have approx (j) : ∃ u, dist (stripMap (c.θ j) u) (y j) < δ / M := by
    obtain ⟨_,⟨u,rfl⟩,hu⟩ := Metric.mem_closure_iff.mp (c.dense j (y j)) (δ / M)
      (div_pos hd hM)
    exact ⟨u, by rwa [dist_comm]⟩
  choose u hu using approx
  let a : Grid c := Multiplicative.ofAdd u
  refine ⟨a ^ M * v, ?_, fun j => ?_⟩
  · rw [map_mul,map_pow,pow_card_eq_one,one_mul]
  · change ‖stripMap (c.θ j) (M • u j + Multiplicative.toAdd v j) - z j‖ < δ
    rw [map_add,map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ]
    have he : (M:ℝ) • y j = z j - stripMap (c.θ j) (Multiplicative.toAdd v j) :=
      smul_inv_smul₀ hM.ne' _
    rw [show ∀ A B C : c.I j → ℝ, A + B - C = A - (C - B) by intros; abel, ← he,
      ← smul_sub, norm_smul,Real.norm_of_nonneg hM.le,← dist_eq_norm,mul_comm]
    exact (lt_div_iff₀ hM).mp (hu j)

omit [Fintype J] in
theorem rounded_residue (M : ℕ) (a b : ℤ)
    (h : ‖(((b-a : ℤ) : ℝ) : AddCircle (M : ℝ))‖ < 1) : (M : ℤ) ∣ b - a := by
  rw [AddCircle.norm_eq] at h
  let t := round ((M:ℝ)⁻¹ * ((b-a:ℤ):ℝ))
  have hh : |(b-a) - t * M| < (1:ℤ) := by exact_mod_cast h
  obtain ⟨hl,hr⟩ := abs_lt.mp hh
  exact ⟨t, by rw [mul_comm]; omega⟩

omit [Fintype J] in
theorem rounded_centers_separate (c : Coordinates J) (q : Grid c →* G)
    (v w : Grid c)
    (eq : address c (fun j => (c.q j).toNat * Fintype.card G) v =
          address c (fun j => (c.q j).toNat * Fintype.card G) w)
    (close : ∀ j i,
      ‖(((((Multiplicative.toAdd w j).2 i - (Multiplicative.toAdd v j).2 i : ℤ) : ℝ))
        : AddCircle (Fintype.card G : ℝ))‖ < 1) :
    q v = q w := by
  have hd (j) : (Fintype.card G : ℤ) ∣ primary c w j - primary c v j := by
    have h := congrFun eq j
    have hc := (ZMod.intCast_eq_intCast_iff_dvd_sub
      (c.d j + c.q j * primary c v j) (c.d j + c.q j * primary c w j)
      ((c.q j).toNat * Fintype.card G)).mp (Multiplicative.ofAdd.injective h)
    rw [Nat.cast_mul,Int.toNat_of_nonneg (c.pos j).le,add_sub_add_left_eq_sub,
      ← mul_sub] at hc
    exact (mul_dvd_mul_iff_left (c.pos j).ne').mp hc
  choose b hb using hd
  choose d hd using fun j i => rounded_residue _ _ _ (close j i)
  let u : Grid c := Multiplicative.ofAdd (fun j => (b j, d j))
  have heq : w = u ^ Fintype.card G * v := by
    apply Multiplicative.toAdd.injective
    funext j
    change Multiplicative.toAdd w j = Fintype.card G • (b j, d j) + Multiplicative.toAdd v j
    apply Prod.ext
    · change primary c w j = Fintype.card G • b j + primary c v j
      rw [nsmul_eq_mul]
      exact sub_eq_iff_eq_add.mp (hb j)
    · funext i
      change (Multiplicative.toAdd w j).2 i =
        Fintype.card G • (d j i) + (Multiplicative.toAdd v j).2 i
      rw [nsmul_eq_mul]
      exact sub_eq_iff_eq_add.mp (hd j i)
  rw [heq,map_mul,map_pow,pow_card_eq_one,one_mul]

