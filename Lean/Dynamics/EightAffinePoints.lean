import Dynamics.EightAffineNecessity
import Dynamics.EightAffineCharacters
import Dynamics.EightAffineTranslate
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

/-! # Character separation on a compact metrizable abelian group

Under Haar probability the translation operators have a stationary law.
The simultaneous diagonalization in the project gives enough continuous
characters to distinguish all points. -/
open MeasureTheory
noncomputable section
namespace Dynamics.JointRotation.Affine

set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 2200

variable {K : Type} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
  [MeasurableSpace K] [BorelSpace K] [CompactSpace K] [T2Space K] [SecondCountableTopology K]
  (μ : Measure K) [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ]

omit [T2Space K] [SecondCountableTopology K] [IsProbabilityMeasure μ] in
theorem shift_continuous (f : Lp ℂ 2 μ) : Continuous fun a => shift μ a f := by
  let t (a : K) : C(K,K) := ⟨(a + ·),continuous_const.add continuous_id⟩
  have ct : Continuous t :=
    ContinuousMap.continuous_of_continuous_uncurry t continuous_add
  exact (show Continuous (fun _ : K => f) from continuous_const).compMeasurePreservingLp ct
    (measurePreserving_add_left μ) (by norm_num)

include μ in
theorem points (x y : K) (ne : x ≠ y) :
    ∃ m : K → Circle, (Continuous m ∧ ∀ a d, m (a+d) = m a * m d) ∧ m x ≠ m y := by
  letI : Fact ((2:ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  letI : MeasurableSpace (Lp ℂ 2 μ) := borel _
  letI : BorelSpace (Lp ℂ 2 μ) := ⟨rfl⟩
  have mv (f : Lp ℂ 2 μ) : Measurable fun a => shiftIso μ a f :=
    (shift_continuous μ f).measurable
  have inv (a : K) (f : Lp ℂ 2 μ) :
      μ.map (fun d => shift μ a (shiftIso μ d f)) = μ.map (fun d => shiftIso μ d f) := by
    change μ.map (fun d => shift μ a (shift μ d f)) = μ.map (fun d => shift μ d f)
    simp_rw [← shift_add]
    rw [show (fun d => shift μ (a+d) f) = (fun d => shift μ d f) ∘ (a + ·) from rfl,
      ← Measure.map_map (shift_continuous μ f).measurable (measurePreserving_add_left μ a).measurable,
      (measurePreserving_add_left μ a).map_eq]
  obtain ⟨J,b,diag⟩ := Plane.diagonalize_stationary (shift μ)
    (fun a f g => (shiftIso μ a).inner_map_map f g)
    (fun a d f => by rw [← shift_add,← shift_add,add_comm]) (shiftIso μ) mv inv
  exact eigen_separation (shift μ) (shift_add μ) (shift_continuous μ) b diag (shift_ne μ ne)

end Dynamics.JointRotation.Affine

/-! # Invariant projection limit under cancellation for arbitrary affine systems -/
open MeasureTheory
noncomputable section
namespace Dynamics.JointRotation.Affine

set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 2300

variable {ι K : Type} [AddCommGroup K] [TopologicalSpace K]

def lifts (A : ι → K ≃ₜ+ K) : Subgroup (AddAut (D K)) :=
  Subgroup.closure (Set.range fun i => lift (A i))

def generator (A : ι → K ≃ₜ+ K) (i : ι) : lifts A :=
  ⟨lift (A i),Subgroup.subset_closure ⟨i,rfl⟩⟩

def commLifts (A : ι → K ≃ₜ+ K) (co : ∀ i j x, A i (A j x) = A j (A i x)) :
    CommGroup (lifts A) :=
  Subgroup.closureCommGroupOfComm (k := Set.range fun i => lift (A i)) (by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    exact lift_commute _ _ (co i j))

theorem sufficiency [Fintype ι] {ρ : ℕ → Times ι → ℝ}
    (hl : ∀ n, Law (ρ n)) (hc : Cancels ρ) : GlobalAffine ρ := by
  intro X _ _ _ _ _ _ _ _ μ _ _ U A b aff co f hf
  letI : CommGroup (lifts A) := commLifts A co
  have hpts (x y : X) (ne : x ≠ y) : ∃ m : D X, eval m x ≠ eval m y := by
    obtain ⟨m,hm,hm'⟩ := points μ x y ne
    exact ⟨Additive.ofMul (⟨m,hm⟩ : chars X),hm'⟩
  exact affine_invariant_limit hl hc μ (χ := eval) value label sep (a := generator A)
    (L := fun i => (A i).toAddEquiv) (b := b)
    (fun i x => (aff i x).trans (add_comm _ _)) (fun i => dual (A i)) cont hpts
    (fun i => preserve μ (U i) (A i) (b i) (aff i)) f hf

/-- Universal unweighted affine criterion. No commutation of the affine
transformations themselves or individual ergodicity is assumed. -/
theorem affine_iff_fourier [Fintype ι] {ρ : ℕ → Times ι → ℝ}
    (hl : ∀ n, Law (ρ n)) : GlobalAffine ρ ↔ Cancels ρ :=
  ⟨necessity,sufficiency hl⟩

end Dynamics.JointRotation.Affine
