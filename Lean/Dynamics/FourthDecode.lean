import Dynamics.JRotationBM
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/-! # Measurable representatives for codes of exact lines

One code specifies a sequence of test functions. We use the limit where
it exists and has unit modulus, assigning one elsewhere. A summable
sequence of approximation errors guarantees recovery almost everywhere.
-/

open Filter MeasureTheory Topology
open scoped Classical ENNReal
noncomputable section
namespace Dynamics.JointRotation.Join

variable {K : Type}

def decode (F : ℕ → K → ℂ) (c : ℕ → ℕ) (x : K) : ℂ :=
  let a := fun n => F (c n) x
  if (∃ z, Tendsto a atTop (𝓝 z)) ∧ ‖limUnder atTop a‖ = 1 then limUnder atTop a else 1

theorem decode_unit (F : ℕ → K → ℂ) (c : ℕ → ℕ) (x : K) : ‖decode F c x‖ = 1 := by
  dsimp only [decode]
  split
  · rename_i h
    exact h.2
  · exact norm_one

variable [MeasurableSpace K] {F : ℕ → K → ℂ}

theorem decode_meas (hF : ∀ n, BM (F n)) :
    Measurable (fun z : (ℕ → ℕ) × K => decode F z.1 z.2) := by
  let A := fun n (z : (ℕ → ℕ) × K) => F (z.1 n) z.2
  have m : Measurable (fun z : K × ℕ => F z.2 z.1) :=
    measurable_from_prod_countable fun n => (hF n).1
  have ma (n) : Measurable (A n) :=
    m.comp (measurable_snd.prodMk ((measurable_pi_apply n).comp measurable_fst))
  have ml : Measurable (fun z => limUnder atTop (fun n => A n z)) :=
    (StronglyMeasurable.limUnder (l := atTop) (fun n => (ma n).stronglyMeasurable)).measurable
  exact Measurable.ite ((measurableSet_exists_tendsto (l := atTop) ma).inter
    (measurableSet_eq_fun ml.norm measurable_const)) ml measurable_const

variable {μ : Measure K} [IsProbabilityMeasure μ] {f : K → ℂ} {c : ℕ → ℕ}

/-- The strong pointwise recovery uses only summability of the L¹ errors. -/
theorem decode_eq_of_summable (hF : ∀ n, BM (F n)) (hf : Measurable f)
    (uf : ∀ x, ‖f x‖ = 1)
    (hs : Summable (fun n => ∫ x, ‖f x - F (c n) x‖ ∂μ)) :
    decode F c =ᵐ[μ] f := by
  have bf : BM f := ⟨hf,1,zero_le_one,fun x => (uf x).le⟩
  let E := fun n x => f x - F (c n) x
  have hi (n) : Integrable (E n) μ := (bf.sub (hF (c n))).int
  have hm (n) : AEMeasurable (fun x => ‖E n x‖ₑ) μ := (hi n).1.enorm
  have fin : (∫⁻ x, ∑' n, ‖E n x‖ₑ ∂μ) ≠ ∞ := by
    rw [lintegral_tsum hm]
    simp_rw [← ofReal_integral_norm_eq_lintegral_enorm (hi _)]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => integral_nonneg fun x => norm_nonneg _) hs]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top' (AEMeasurable.ennreal_tsum hm) fin] with x hx
  have sum : Summable (fun n => (‖E n x‖₊ : ℝ)) :=
    ENNReal.tsum_coe_ne_top_iff_summable_coe.mp hx.ne
  have conv : Tendsto (fun n => F (c n) x) atTop (𝓝 (f x)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact sum.tendsto_atTop_zero.congr (fun n => norm_sub_rev (f x) (F (c n) x))
  unfold decode
  exact (if_pos ⟨⟨f x,conv⟩,by rw [conv.limUnder_eq,uf]⟩).trans conv.limUnder_eq

theorem decode_eq (hF : ∀ n, BM (F n)) (hf : Measurable f) (uf : ∀ x, ‖f x‖ = 1)
    (approx : ∀ n, (∫ x, ‖f x - F (c n) x‖ ∂μ) < (1/2:ℝ)^n) :
    decode F c =ᵐ[μ] f :=
  decode_eq_of_summable hF hf uf (Summable.of_nonneg_of_le
    (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun n => (approx n).le)
    summable_geometric_two)

end Dynamics.JointRotation.Join
