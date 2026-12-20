import Dynamics.EightAffineAction
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # The universal affine invariant projection test

Only the linear parts must commute. Both the action on characters and
the measure-preservation of each affine map will be deduced. -/
open MeasureTheory MeasurableSpace Filter Topology
noncomputable section
namespace Dynamics.JointRotation.Affine

def GlobalAffine {ι : Type} [Fintype ι] (ρ : ℕ → Times ι → ℝ) : Prop :=
  ∀ {K : Type} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
    [MeasurableSpace K] [BorelSpace K] [CompactSpace K] [T2Space K] [SecondCountableTopology K]
    (μ : Measure K) [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ]
    (U : ι → Equiv.Perm K) (A : ι → K ≃ₜ+ K) (b : ι → K),
    (∀ i x, U i x = A i x + b i) → (∀ i j x, A i (A j x) = A j (A i x)) →
    ∀ f : ι → K → ℂ, (∀ i, BM (f i)) →
    Tendsto (fun n => ∫ x, ‖average (ρ n) U f x -
      ∏ i, μ[f i|invariants (U i)] x‖ ^ 2 ∂μ) atTop (𝓝 0)

theorem preserve {K : Type} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
    [MeasurableSpace K] [BorelSpace K] [CompactSpace K] [T2Space K]
    (μ : Measure K) [μ.IsAddHaarMeasure]
    (U : Equiv.Perm K) (A : K ≃ₜ+ K) (b : K) (aff : ∀ x, U x = A x + b) :
    Pres μ U := by
  have eq : ⇑U = (b + ·) ∘ A := funext fun x => (aff x).trans (add_comm _ _)
  have hu : MeasurePreserving U μ μ := by
    rw [eq]
    exact (measurePreserving_add_left μ b).comp (AddMonoidHom.measurePreserving
      (f := A.toAddEquiv.toAddMonoidHom) A.continuous A.surjective rfl)
  have hi : Measurable ⇑U⁻¹ := by
    have he : ⇑U⁻¹ = fun y => A.symm (y-b) := by
      funext y
      apply U.injective
      rw [Equiv.Perm.apply_inv_self,aff,A.apply_symm_apply,sub_add_cancel]
    rw [he]
    exact (A.symm.continuous.comp (continuous_id.sub continuous_const)).measurable
  let e : K ≃ᵐ K := ⟨U,hu.measurable,hi⟩
  intro n
  cases n with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast,zpow_natCast,Equiv.Perm.coe_pow]
    exact hu.iterate n
  | negSucc n =>
    rw [zpow_negSucc,← inv_pow,Equiv.Perm.coe_pow]
    exact (MeasurePreserving.symm e hu).iterate _

end Dynamics.JointRotation.Affine
