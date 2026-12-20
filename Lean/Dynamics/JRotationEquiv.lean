import Dynamics.JRotationTorus

open Filter MeasureTheory Topology
noncomputable section
namespace Dynamics.JointRotation
variable {ι : Type} [Fintype ι] {ρ : ℕ → (ι → ℤ) → ℝ}

/-- Global test confined to the individual pure-point parts. The underlying
systems need not themselves have discrete spectrum, and commutation is not used. -/
def PureGlobal (ρ : ℕ → (ι → ℤ) → ℝ) : Prop :=
  ∀ {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (U : ι → Equiv.Perm X), (∀ i, Ergodic (U i) μ) →
    (∀ i, Measurable ⇑(U i)⁻¹) →
    ∀ f : ι → X → ℂ, (∀ i, Approx μ (U i) (f i)) →
      Tendsto (fun n => ∫ x, ‖average (ρ n) U f x - ∏ i, ∫ y, f i y ∂μ‖ ^ 2 ∂μ)
        atTop (𝓝 0)

/-- All compact subgroups of countable products of circles, with individually
ergodic translations and arbitrary bounded measurable observables. -/
def TorusGlobal (ρ : ℕ → (ι → ℤ) → ℝ) : Prop :=
  ∀ {κ : Type} [Countable κ] (K : Subgroup (κ → Circle)) [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (μ : Measure K)
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.WeaklyRegular]
    (a : ι → K), (∀ i, Ergodic (fun x => a i * x) μ) →
    ∀ f : ι → K → ℂ, (∀ i, BM (f i)) →
      Tendsto (fun n => ∫ x, ‖average (ρ n) (fun i => MulAction.toPermHom K K (a i)) f x -
        ∏ i, ∫ y, f i y ∂μ‖ ^ 2 ∂μ) atTop (𝓝 0)

theorem PureGlobal.torus (h : PureGlobal ρ) : TorusGlobal ρ := by
  intro κ _ K _ _ _ μ _ _ _ a he f hf
  refine h μ (fun i => MulAction.toPermHom K K (a i)) he ?_ f
    (fun i => torus_approx K μ (a i) (hf i))
  intro i
  rw [← map_inv]
  exact (continuous_const.mul continuous_id : Continuous (fun x : K => (a i)⁻¹ * x)).measurable

theorem TorusGlobal.fourier_test (h : TorusGlobal ρ) (θ : ι → Circle) (hne : θ ≠ 1) :
    Tendsto (fun n => fourier (ρ n) θ) atTop (𝓝 0) := by
  let K := (Subgroup.zpowers θ).topologicalClosure
  letI : CompactSpace K :=
    isCompact_iff_compactSpace.mp (Subgroup.zpowers θ).isClosed_topologicalClosure.isCompact
  letI : MeasurableSpace K := borel K
  letI : BorelSpace K := ⟨rfl⟩
  let a : K := ⟨θ, (Subgroup.zpowers θ).le_topologicalClosure
    (Subgroup.mem_zpowers_iff.mpr ⟨1, zpow_one _⟩)⟩
  let C : TopologicalSpace.PositiveCompacts K :=
    ⟨⟨Set.univ, isCompact_univ⟩, by rw [interior_univ]; exact Set.univ_nonempty⟩
  let μ : Measure K := Measure.haarMeasure C
  letI : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self (K₀ := C)⟩
  have he : Ergodic (fun x : K => a * x) μ :=
    ergodic_mul_left_of_denseRange_zpow (dense_generator θ a rfl) μ
  have hf : ∀ i, Measurable (fun y : K => (y.val i : ℂ)) := by
    intro i
    have hc : Continuous (fun z : Circle => (z : ℂ)) := continuous_subtype_val
    exact (hc.comp ((continuous_apply i).comp continuous_subtype_val)).measurable
  have hs := h K μ (fun _ => a) (fun _ => he) (fun i y => (y.val i : ℂ))
    (fun i => ⟨hf i,1,zero_le_one,fun _ => (Circle.norm_coe _).le⟩)
  simp_rw [rotation_error μ a hne] at hs
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using hs.sqrt

/-- Theorem A on all individually pure-point inputs. -/
theorem pure_iff_fourier (hl : ∀ n, Law (ρ n)) :
    PureGlobal ρ ↔
      ∀ θ : ι → Circle, θ ≠ 1 → Tendsto (fun n => fourier (ρ n) θ) atTop (𝓝 0) := by
  refine ⟨fun h => TorusGlobal.fourier_test (PureGlobal.torus h), ?_⟩
  intro h X _ μ _ U he hi f hf
  exact pure_point hl h he hi hf

/-- Theorem A on all toral rotations, including finite groups, profinite inverse
limits with countably many coordinates, and disconnected closed subgroups. -/
theorem torus_iff_fourier (hl : ∀ n, Law (ρ n)) :
    TorusGlobal ρ ↔
      ∀ θ : ι → Circle, θ ≠ 1 → Tendsto (fun n => fourier (ρ n) θ) atTop (𝓝 0) :=
  ⟨TorusGlobal.fourier_test, fun h => PureGlobal.torus ((pure_iff_fourier hl).mpr h)⟩

end Dynamics.JointRotation

