import Dynamics.FifthAlternateSpectra

/-! # Explicit convolution obstruction

Choose the scalar spectral measures once. Every nontrivial partition
forces the convolution from the first block to overlap the reflection
of the convolution from the other block, in every common direction.
-/
noncomputable section
open MeasureTheory Filter Finset
open scoped Classical ComplexConjugate
namespace Dynamics.JointRotation.Join
open Diagonal
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 1024
local instance msProduct : MeasurableSpace Circle := borel Circle
local instance bsProduct : BorelSpace Circle := ⟨rfl⟩
variable {ι X : Type} [MeasurableSpace X] {μ : Measure X}
    {v : Tests ι X} {T : Equiv.Perm X}

def blockConvolution (σ : Slots ι → Measure Circle) (t : Finset (Slots ι)) (r : ℤ) :
    Measure Circle :=
  (Measure.pi (fun j : t => σ j.val)).map (fun z => (∏ j, z j) ^ r)

instance finite_blockConvolution {σ : Slots ι → Measure Circle}
    [∀ j, IsFiniteMeasure (σ j)] {t : Finset (Slots ι)} {r : ℤ} :
    IsFiniteMeasure (blockConvolution σ t r) := by
  unfold blockConvolution
  infer_instance

theorem spectrum_blockConvolution {σ : Slots ι → Measure Circle}
    [∀ j, IsFiniteMeasure (σ j)]
    (h : ∀ j p, corr2 μ T T (v j) (v j) p = ∫ z, corrWave z p ∂σ j)
    (t : Finset (Slots ι)) (r : ℤ) :
    BlockSpectrum μ T v t (fun a => r*a) (blockConvolution σ t r) := by
  intro k a
  let F := fun z : t → Circle => (∏ j, z j)^r
  have mF : Continuous F := (continuous_finset_prod _ (fun j _ => continuous_apply j)).zpow _
  have mG : Continuous (fun z : Circle => (z:ℂ)^a * conj ((z:ℂ)^k)) :=
    (SpectralCut.character a).continuous.mul (SpectralCut.character k).continuous.star
  rw [blockConvolution,integral_map mF.measurable.aemeasurable mG.aestronglyMeasurable]
  have prod := @integral_fintype_prod_eq_prod ℂ _ t _ (fun _ => Circle)
    (fun _ z => corrWave z (r*a,r*k)) (fun j => ⟨σ j.val⟩)
    (fun j => show SigmaFinite (σ j.val) from inferInstance)
  rw [← prod_coe_sort]
  refine Eq.trans ?_ (prod.symm.trans ?_)
  · exact prod_congr rfl (fun j _ => h j.val (r*a,r*k))
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  simp only [F,corrWave,wave,← coe_pow,prod_mul_distrib,← map_prod,← zpow_mul]
  change (∏ j, Circle.coeHom (z j ^ (r*a))) * conj (∏ j, Circle.coeHom (z j ^ (r*k))) = _
  rw [← map_prod,← map_prod,prod_zpow,prod_zpow]
  rfl

variable [Fintype ι] [IsProbabilityMeasure μ] {U : ι → Equiv.Perm X}
  {u : Ultrafilter ℕ} {ρ : ℕ → Times ι → ℝ} {s : Finset (Slots ι)}

theorem Minimal.convolution_obstruction (hs : Minimal μ U ρ u s)
    (hl : ∀ r, Law (ρ r))
    (hu : ∀ i, Pres μ (U i)) (co : ∀ i j, Commute (U i) (U j))
    (hv : ∀ j, Measurable (v j)) (bv : ∀ j x, ‖v j x‖ ≤ 1)
    (nz : moment μ U ρ u s v ≠ 0) (i : ι) :
    ∃ σ : Slots ι → Measure Circle, (∀ j, IsFiniteMeasure (σ j)) ∧
      (∀ j p, corr2 μ (U i) (U i) (v j) (v j) p = ∫ z, corrWave z p ∂σ j) ∧
      ∀ t b, t ⊂ s → b ⊂ s → Disjoint t b → t ∪ b = s →
        ¬ (blockConvolution σ t 1) ⟂ₘ (blockConvolution σ b (-1)) := by
  choose σ fin rep using fun j =>
    spectral_measure (hu i) (g := v j) ⟨hv j,1,zero_le_one,bv j⟩
  refine ⟨σ,fin,rep,?_⟩
  intro t b lt lb disj union
  refine hs.spectral_overlap hl hu co hv bv nz lt lb disj union i ?_ ?_
  · simpa only [one_mul,id_eq] using spectrum_blockConvolution rep t 1
  · simpa only [neg_one_mul] using spectrum_blockConvolution rep b (-1)

end Dynamics.JointRotation.Join
