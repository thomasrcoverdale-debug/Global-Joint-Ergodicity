import Dynamics.EightDualTests
import Dynamics.EightMixDensity

/-! # Mixing and the exceptional triple on the concrete compact dual
The product uses the same finite-character argument as each single
transformation, with pairs of frequencies. -/
open MeasureTheory Filter Topology
open scoped Classical
noncomputable section
namespace Dynamics.ThreeDot
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 2400

variable {X R : Type} [AddCommGroup R]

theorem Waves.mix [TopologicalSpace X] [MeasurableSpace X] [CompactSpace X]
    [T2Space X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ] [μ.WeaklyRegular]
    {χ : R → X → ℂ} {U : Equiv.Perm X} (s : System χ)
    (c : Continuous U) (mp : MeasurePreserving U μ μ)
    (test : ∀ a b, Factorizes μ (fun n => ⇑(U^n)) (fun _ => id) (χ a) (χ b)) :
    Mixing μ U := by
  refine Mixing.of_algebra mp (alg s) (separates s) ?_
  intro f g hf hg
  have ct (n : ℕ) : Continuous ⇑(U^n) := by
    induction n with
    | zero => exact continuous_id
    | succ n ih =>
      rw [pow_succ']
      exact c.comp ih
  have eq := Factorizes.bilinear (p := ⇑f) (q := ⇑g) s ct (fun _ => continuous_id) test hf hg
  exact tendsto_const_nhds.congr' (EventuallyEq.symm eq)

variable [Countable R]

instance dual_secondCountable : SecondCountableTopology (dual R) := by
  exact Topology.IsEmbedding.subtypeVal.secondCountableTopology

omit [Countable R] in
theorem mix_pull (sep : Separates R) {f : AddAut R} (hf : Escapes f) :
    Mixing (haar R) (pull f) :=
  Waves.mix (ev_system R) (pull_cont f) (pull_pres f) (ev_fact sep hf)

theorem mix_pair (sep : Separates R) {f g : AddAut R} (hf : Escapes f) (hg : Escapes g) :
    Mixing ((haar R).prod (haar R)) ((pull f).prodCongr (pull g)) :=
  Waves.mix (duo_system R) ((pull_cont f).prodMap (pull_cont g))
    ((pull_pres f).prod (pull_pres g)) (duo_fact sep hf hg)

theorem dual_example (sep : Separates R) (f g : AddAut R) (comm : Commute f g)
    (esc : ∀ h, h = f ∨ h = g ∨ h = f * g⁻¹ ∨ h = g * f⁻¹ →
      ∀ a b : R, a ≠ 0 → ∀ᶠ n : ℕ in atTop, (h ^ n) a ≠ b)
    (a : R) (ne : a ≠ 0) (two : a+a = 0)
    (triple : ∀ k : ℕ, a + (f^k) a + (g^k) a = 0 ↔ ∃ j : ℕ, k = 2^j) :
    Example (haar R) (pull f) (pull g) (ev a) := by
  have hf : Escapes f := esc f (Or.inl rfl)
  have hg : Escapes g := esc g (Or.inr (Or.inl rfl))
  refine ⟨pull_commute comm,pull_pres f,pull_pres g,(pull_cont f⁻¹).measurable,
    (pull_cont g⁻¹).measurable,mix_pull sep hf,mix_pull sep hg,?_,?_,
    mix_pair sep hf hg,(ev_cont a).measurable,ev_norm a,?_,?_,?_⟩
  · have h := mix_pull sep (f := f * g⁻¹) (esc _ (Or.inr (Or.inr (Or.inl rfl))))
    rwa [comm.inv_right.eq,pull_mul,pull_inv] at h
  · have h := mix_pull sep (f := g * f⁻¹) (esc _ (Or.inr (Or.inr (Or.inr rfl))))
    rwa [comm.symm.inv_right.eq,pull_mul,pull_inv] at h
  · intro x
    rw [← ev_neg,neg_eq_of_add_eq_zero_left two]
  · rw [ev_integral sep,if_neg ne]
  · intro k
    simp only [ev_pow,← ev_add,ev_integral sep,triple k]

end Dynamics.ThreeDot
