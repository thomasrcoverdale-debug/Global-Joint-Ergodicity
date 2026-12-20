import Dynamics.EightAffineWeighted
import Dynamics.EightAffineBessel
import Dynamics.EightAffineExtend

/-! # The affine maps proposition

The sampling hypothesis uses strictly increasing subsequences on the
profinite completion of the whole time lattice. Each pure point
projection is onto the eigenfunction field of the individual map.
The conclusion is uniform over all complex weights dominated by the
row at hand. The functions may be arbitrary representatives of
essentially bounded measurable classes. -/
open MeasureTheory Filter Topology MeasurableSpace
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Affine
open Offset

set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 2400

variable {ι K : Type} [Fintype ι] {ρ : ℕ → Times ι → ℝ}

def ProfiniteLimits {J : Type} (q : ℕ → Times J → ℝ) : Prop :=
  ∀ (s : ℕ → ℕ), StrictMono s → ∀ (ν : Measure (Completion J)) [IsProbabilityMeasure ν],
    Flat embed (fun n => q (s n)) ν → ν ≪ Joint.hatHaar (Integers J)

omit [Fintype ι] in
theorem ProfiniteLimits.cofinal (ac : ProfiniteLimits ρ) : ProfiniteAC ρ := by
  intro s h ν _ flat
  obtain ⟨t,ht,st⟩ := strictMono_subseq_of_tendsto_atTop h
  exact ac (s ∘ t) st ν (flat.refine ht.tendsto_atTop)

variable [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
    [MeasurableSpace K] [BorelSpace K] [CompactSpace K] [T2Space K]
    (μ : Measure K) [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ]
    (U : ι → Equiv.Perm K) (A : ι → K ≃ₜ+ K) (b : ι → K)
    (aff : ∀ i x, U i x = A i x + b i) (co : ∀ i j x, A i (A j x) = A j (A i x))

include aff co

theorem character_alternatives (hl : ∀ n, Law (ρ n)) (ac : ProfiniteLimits ρ) :
    Alternatives μ U (fun i => pureField μ (U i)) ρ := by
  letI : CommGroup (lifts A) := commLifts A co
  have hu i := preserve μ (U i) (A i) (b i) (aff i)
  have eq (i) (x) : U i x = b i + (A i).toAddEquiv x := (aff i x).trans (add_comm _ _)
  have d (i) (v : D K) (x : K) : eval v ((A i).toAddEquiv x) = eval (generator A i • v) x := rfl
  intro u
  by_cases fin : ∀ i, (Set.range fun n : ℤ => (generator A i ^ n) • u i).Finite
  · left
    intro i
    have hm : Measurable ⇑(U i) := by simpa using (hu i 1).measurable
    have pol := finite_affine_poly μ (χ := eval) value (eq i) (d i) hm
      (fun v => (cont v).measurable) (u i) (fin i)
    exact condExp_of_aestronglyMeasurable' (pureField_le μ (U i)) (poly_pure (hu i) pol) pol.bm.int
  · right
    obtain ⟨i,inf⟩ := not_forall.mp fin
    refine ⟨⟨i,moving_projection (χ := eval) value label sep (eq i) (d i) (hu i)
      (fun v => (cont v).measurable) (u i) inf⟩,?_⟩
    have move : (Set.range fun n : ℤ => (lift (A i) ^ n) • u i).Infinite := by
      have e (n : ℤ) : (generator A i ^ n) • u i = (lift (A i) ^ n) • u i := by
        change (((generator A i ^ n : lifts A) : AddAut (D K)) • u i) = _
        rw [Subgroup.coe_zpow]
        rfl
      simp_rw [e] at inf
      exact inf
    exact weighted_characters hl ac.cofinal μ U A b aff co u i move

variable [SecondCountableTopology K]

theorem affine_reduction (hl : ∀ n, Law (ρ n)) (ac : ProfiniteLimits ρ)
    (f : ι → K → ℂ) (hf : ∀ i, EssentialTest μ (f i)) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ l : Times ι → ℂ, (∀ x, ‖l x‖ ≤ ρ n x) →
      Real.sqrt (∫ x, ‖complexAverage l U f x -
        complexAverage l U (fun i => μ[f i|pureField μ (U i)]) x‖ ^ 2 ∂μ) < ε := by
  have hu i := preserve μ (U i) (A i) (b i) (aff i)
  choose g hg e using fun i => (hf i).represent
  have e' i : μ[f i|pureField μ (U i)] =ᵐ[μ] μ[g i|pureField μ (U i)] := condExp_congr_ae (e i)
  have step := character_alternatives μ U A b aff co hl ac
  filter_upwards [weighted_dense hl hu (fun i => pureField_le μ (U i)) step g hg ε he] with n hn
  intro l bound
  refine lt_of_eq_of_lt (congrArg Real.sqrt (integral_congr_ae ?_)) (hn l bound)
  filter_upwards [average_congr_all_weights hu e,average_congr_all_weights hu e'] with x hx hy
  rw [hx l,hy l]

theorem affine_invariant (hl : ∀ n, Law (ρ n)) (hc : Cancels ρ)
    (f : ι → K → ℂ) (hf : ∀ i, EssentialTest μ (f i)) :
    Tendsto (fun n => ∫ x, ‖average (ρ n) U f x -
      ∏ i, μ[f i|invariants (U i)] x‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  have hu i := preserve μ (U i) (A i) (b i) (aff i)
  choose g hg e using fun i => (hf i).represent
  have e' i : μ[f i|invariants (U i)] =ᵐ[μ] μ[g i|invariants (U i)] := condExp_congr_ae (e i)
  refine (sufficiency hl hc μ U A b aff co g hg).congr' (Eventually.of_forall fun n => ?_)
  apply integral_congr_ae
  filter_upwards [average_congr_all_weights hu e,ae_all_iff.mpr e'] with x hx hy
  have he : average (ρ n) U f x = average (ρ n) U g x := hx (fun m => (ρ n m : ℂ))
  simp only [he,hy]

end Dynamics.JointRotation.Affine

namespace Dynamics.JointRotation.Affine

def EssentialAffine {ι : Type} [Fintype ι] (ρ : ℕ → Times ι → ℝ) : Prop :=
  ∀ {K : Type} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
    [MeasurableSpace K] [BorelSpace K] [CompactSpace K] [T2Space K] [SecondCountableTopology K]
    (μ : Measure K) [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ]
    (U : ι → Equiv.Perm K) (A : ι → K ≃ₜ+ K) (b : ι → K),
    (∀ i x, U i x = A i x + b i) → (∀ i j x, A i (A j x) = A j (A i x)) →
    ∀ f : ι → K → ℂ, (∀ i, EssentialTest μ (f i)) →
    Tendsto (fun n => ∫ x, ‖average (ρ n) U f x -
      ∏ i, μ[f i|invariants (U i)] x‖ ^ 2 ∂μ) atTop (𝓝 0)

/-- The universal criterion on all representatives of bounded classes. -/
theorem essential_affine_iff_fourier {ι : Type} [Fintype ι] {ρ : ℕ → Times ι → ℝ}
    (hl : ∀ n, Law (ρ n)) : EssentialAffine ρ ↔ Cancels ρ := by
  constructor
  · intro h
    apply necessity
    intro X _ _ _ _ _ _ _ _ μ _ _ U A b aff co f hf
    exact h μ U A b aff co f (fun i => (hf i).essential)
  · intro hc X _ _ _ _ _ _ _ _ μ _ _ U A b aff co
    exact affine_invariant μ U A b aff co hl hc

end Dynamics.JointRotation.Affine
