import Dynamics.JSpecBase
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Compactness for finite spectral measures.
A single ultrafilter is used for all test functions. Its limits define
a positive real functional, represented by the Riesz–Markov theorem. -/

open Filter MeasureTheory Topology CompactlySupported
noncomputable section
namespace Dynamics.JointRotation

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X]

/-- Existence of a joint weak limit along an arbitrary ultrafilter. -/
theorem weak_limit_real (μ : ℕ → Measure X) [∀ n, IsFiniteMeasure (μ n)]
    (eq : ∀ n, μ n Set.univ = μ 0 Set.univ) (u : Ultrafilter ℕ) :
    ∃ ν : Measure X, IsFiniteMeasure ν ∧ ∀ f : X → ℝ, Continuous f →
      Tendsto (fun n => ∫ x, f x ∂(μ n)) (u : Filter ℕ) (𝓝 (∫ x, f x ∂ν)) := by
  let a : C_c(X, ℝ) → ℕ → ℝ := fun f n => ∫ x, f x ∂(μ n)
  have lim (f : C_c(X, ℝ)) : ∃ r : ℝ, Tendsto (a f) (u : Filter ℕ) (𝓝 r) := by
    obtain ⟨C,hC⟩ := (isCompact_range (map_continuous f).norm).bddAbove
    let b := C * (μ 0).real Set.univ
    have sub : Set.Icc (-b) b ∈ Ultrafilter.map (a f) u := by
      apply Ultrafilter.mem_map.mpr
      apply Filter.Eventually.of_forall
      intro n
      change -b ≤ a f n ∧ a f n ≤ b
      rw [← abs_le, ← Real.norm_eq_abs]
      have hv : (μ n).real Set.univ = (μ 0).real Set.univ := by
        rw [Measure.real, Measure.real, eq n]
      exact (norm_integral_le_of_norm_le_const
        (μ := μ n) (f := (fun x => f x)) (C := C)
        (Eventually.of_forall fun x => hC (Set.mem_range_self x))).trans_eq (by rw [hv])
    obtain ⟨r,_,hr⟩ := isCompact_Icc.ultrafilter_le_nhds' _ sub
    exact ⟨r,hr⟩
  choose L hL using lim
  let Λ : C_c(X, ℝ) →ₗ[ℝ] ℝ := {
    toFun := L
    map_add' := by
      intro f g
      apply tendsto_nhds_unique (hL (f+g))
      apply ((hL f).add (hL g)).congr'
      filter_upwards with n
      exact (integral_add ((map_continuous f).integrable_of_hasCompactSupport f.hasCompactSupport)
        ((map_continuous g).integrable_of_hasCompactSupport g.hasCompactSupport)).symm
    map_smul' := by
      intro c f
      change L (c • f) = c * L f
      apply tendsto_nhds_unique (hL (c • f))
      apply ((hL f).const_mul c).congr'
      filter_upwards with n
      exact (integral_const_mul c f).symm }
  have pos (f : C_c(X, ℝ)) (hf : 0 ≤ f) : 0 ≤ Λ f :=
    ge_of_tendsto (hL f) (Eventually.of_forall fun _ => integral_nonneg hf)
  let ν := RealRMK.rieszMeasure pos
  have fin : IsFiniteMeasure ν := by
    unfold ν RealRMK.rieszMeasure
    infer_instance
  refine ⟨ν,fin,fun f hf => ?_⟩
  let g : C_c(X, ℝ) := ⟨⟨f,hf⟩,HasCompactSupport.of_compactSpace f⟩
  have e : (∫ x, f x ∂ν) = L g := RealRMK.integral_rieszMeasure pos g
  rw [e]
  exact hL g

/-- A common finite positive measure realizes all limiting moments. -/
theorem compact_moments {I : Type*} (k : I → ℂ) (μ : ℕ → Measure X)
    [∀ n, IsFiniteMeasure (μ n)] (eq : ∀ n, μ n Set.univ = μ 0 Set.univ)
    (F : X → I → ℂ) (cf : ∀ m, Continuous (fun x => F x m))
    (h : ∀ m, Tendsto (fun n => ∫ x, F x m ∂(μ n)) atTop (𝓝 (k m))) :
    ∃ ν : Measure X, IsFiniteMeasure ν ∧ ∀ m, (∫ x, F x m ∂ν) = k m := by
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have hu : (u : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨ν,fin,lim⟩ := weak_limit_real μ eq u
  refine ⟨ν,fin,fun m => ?_⟩
  have hi (ρ : Measure X) [IsFiniteMeasure ρ] : Integrable (fun x => F x m) ρ :=
    (cf m).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  apply Complex.ext
  · have limr := lim (fun x => (F x m).re) (Complex.continuous_re.comp (cf m))
    have er (ρ : Measure X) [IsFiniteMeasure ρ] :
        (∫ x, (F x m).re ∂ρ) = (∫ x, F x m ∂ρ).re := integral_re (hi ρ)
    simp only [er] at limr
    exact tendsto_nhds_unique limr (Complex.continuous_re.continuousAt.tendsto.comp
      ((h m).mono_left hu))
  · have limi := lim (fun x => (F x m).im) (Complex.continuous_im.comp (cf m))
    have ei (ρ : Measure X) [IsFiniteMeasure ρ] :
        (∫ x, (F x m).im ∂ρ) = (∫ x, F x m ∂ρ).im := integral_im (hi ρ)
    simp only [ei] at limi
    exact tendsto_nhds_unique limi (Complex.continuous_im.continuousAt.tendsto.comp
      ((h m).mono_left hu))

local instance measJSpecCompact : MeasurableSpace Circle := borel Circle
local instance borelJSpecCompact : BorelSpace Circle := ⟨rfl⟩

theorem limit_moments (k : ZZ → ℂ) (μ : ℕ → Measure Bi) [∀ n, IsFiniteMeasure (μ n)]
    (eq : ∀ n, μ n Set.univ = μ 0 Set.univ)
    (h : ∀ m, Tendsto (fun n => ∫ θ, plane θ m ∂(μ n)) atTop (𝓝 (k m))) :
    ∃ ν : Measure Bi, IsFiniteMeasure ν ∧ ∀ m, (∫ θ, plane θ m ∂ν) = k m := by
  apply compact_moments k μ eq plane _ h
  intro m
  simp only [plane,← coe_pow]
  fun_prop

end Dynamics.JointRotation
