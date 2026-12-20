import Dynamics.SevenFinal

/-! # The two global sequence questions

The averages use exactly the integers from 1 to N. The empirical law
is indexed by N + 1 to give a probability at every natural index. The
proof removes that shift in both directions. The reverse implication
already follows by testing powers of a single ergodic rotation. -/
open Filter MeasureTheory Topology Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Sequences
open Diagonal Convergence
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1800

variable {ι X : Type} [Fintype ι] (a : ι → ℕ → ℤ)
    [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {U : ι → Equiv.Perm X} {f : ι → X → ℂ}

def rows (n : ℕ) : Times ι := fun i => a i (n+1)

def Fourier : Prop :=
  ∀ θ : ι → Circle, θ ≠ 1 →
    Tendsto (fun N : ℕ => (∑ n ∈ range N, ∏ i, (θ i : ℂ) ^ (a i (n+1))) / (N : ℂ))
      atTop (𝓝 0)

def NormLimit (μ : Measure X) (U : ι → Equiv.Perm X) (f : ι → X → ℂ) : Prop :=
  Tendsto (fun N : ℕ => element μ (fun x =>
    (∑ n ∈ range N, ∏ i, f i ((U i ^ (a i (n+1))) x)) / (N : ℂ)))
      atTop (𝓝 (element μ (fun _ => ∏ i, ∫ x, f i x ∂μ)))

def Commuting : Prop :=
  ∀ {Y : Type} [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
    (V : ι → Equiv.Perm Y), (∀ i, Ergodic (V i) ν) →
    (∀ i, Measurable ⇑(V i)⁻¹) → (∀ i j, Commute (V i) (V j)) →
    ∀ F : ι → Y → ℂ, (∀ i, EssentialTest ν (F i)) → NormLimit a ν V F

def SingleMap : Prop :=
  ∀ {Y : Type} [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
    (V : Equiv.Perm Y), Ergodic V ν → Measurable ⇑V⁻¹ →
    ∀ F : ι → Y → ℂ, (∀ i, EssentialTest ν (F i)) → NormLimit a ν (fun _ => V) F

theorem fourier_iff : Fourier a ↔ Cancels (Kuca.empirical (rows a)) := by
  unfold Fourier Cancels
  apply forall_congr'
  intro θ
  apply forall_congr'
  intro _
  rw [← tendsto_add_atTop_iff_nat 1]
  have h (N : ℕ) : fourier (Kuca.empirical (rows a) N) θ =
      (∑ n ∈ range (N+1), ∏ i, (θ i : ℂ) ^ (a i (n+1))) / ((N+1 : ℕ) : ℂ) :=
    Kuca.empirical_mean (rows a) N (fun m => ∏ i, (θ i : ℂ) ^ m i)
  simp_rw [h]

theorem Fourier.cancels {a : ι → ℕ → ℤ} (h : Fourier a) :
    Cancels (Kuca.empirical (rows a)) := (fourier_iff a).mp h

omit [IsProbabilityMeasure μ] in
theorem norm_iff : NormLimit a μ U f ↔
    Tendsto (fun N => avg μ U f (fun t => (Kuca.empirical (rows a) N t : ℂ))) atTop
      (𝓝 (element μ (fun _ => ∏ i, ∫ x, f i x ∂μ))) := by
  unfold NormLimit
  rw [← tendsto_add_atTop_iff_nat 1]
  have h (N : ℕ) : avg μ U f (fun t => (Kuca.empirical (rows a) N t : ℂ)) =
      element μ (fun x =>
        (∑ n ∈ range (N+1), ∏ i, f i ((U i ^ (a i (n+1))) x)) / ((N+1 : ℕ) : ℂ)) := by
    apply congrArg (element μ)
    funext x
    exact Kuca.empirical_mean (rows a) N (fun m => ∏ i, f i ((U i ^ m i) x))
  simp_rw [h]

theorem commuting_iff : Commuting a ↔ GlobalNorm (Kuca.empirical (rows a)) := by
  constructor
  · intro h Y _ ν _ V erg inv co F hF
    exact (norm_iff a).mp (h ν V erg inv co F hF)
  · intro h Y _ ν _ V erg inv co F hF
    exact (norm_iff a).mpr (h ν V erg inv co F hF)

/-- B. Kuca, Joint ergodicity — 40 years on, Problem 1. -/
theorem kuca_problem_one : Commuting a ↔ Fourier a :=
  (commuting_iff a).trans ((theorem_A (Kuca.empirical_law (rows a))).trans (fourier_iff a).symm)

theorem Commuting.single {a : ι → ℕ → ℤ} (h : Commuting a) : SingleMap a := by
  intro Y _ ν _ V he hi F hf
  exact h ν (fun _ => V) (fun _ => he) (fun _ => hi) (fun _ _ => Commute.refl _) F hf

/-- N. Frantzikinakis, Joint ergodicity of sequences, Problem 1. -/
theorem frantzikinakis_problem_one : Fourier a → SingleMap a :=
  fun h => Commuting.single ((kuca_problem_one a).mpr h)

theorem single_necessary {a : ι → ℕ → ℤ} (h : SingleMap a) : Fourier a := by
  apply (fourier_iff a).mpr
  intro θ hne
  let K := (Subgroup.zpowers θ).topologicalClosure
  letI : CompactSpace K :=
    isCompact_iff_compactSpace.mp (Subgroup.zpowers θ).isClosed_topologicalClosure.isCompact
  letI : MeasurableSpace K := borel K
  letI : BorelSpace K := ⟨rfl⟩
  let b : K := ⟨θ, (Subgroup.zpowers θ).le_topologicalClosure
    (Subgroup.mem_zpowers_iff.mpr ⟨1, zpow_one _⟩)⟩
  let C : TopologicalSpace.PositiveCompacts K :=
    ⟨⟨Set.univ, isCompact_univ⟩, by rw [interior_univ]; exact Set.univ_nonempty⟩
  let ν : Measure K := Measure.haarMeasure C
  letI : IsProbabilityMeasure ν := ⟨Measure.haarMeasure_self (K₀ := C)⟩
  have he : Ergodic (MulAction.toPermHom K K b) ν :=
    ergodic_mul_left_of_denseRange_zpow (dense_generator θ b rfl) ν
  have hi : Measurable ⇑(MulAction.toPermHom K K b)⁻¹ := by
    rw [← map_inv]
    exact (continuous_const.mul continuous_id : Continuous (fun x : K => b⁻¹ * x)).measurable
  have hf : ∀ i, EssentialTest ν (fun y : K => (y.val i : ℂ)) := by
    intro i
    have hc : Continuous (fun z : Circle => (z : ℂ)) := continuous_subtype_val
    exact BM.essential ⟨(hc.comp ((continuous_apply i).comp continuous_subtype_val)).measurable,
      1,zero_le_one,fun _ => (Circle.norm_coe _).le⟩
  have t := (norm_iff a).mp (h ν _ he hi _ hf)
  have s := (tendsto_iff_norm_sub_tendsto_zero.mp t).pow 2
  have hu := Pres.of_ergodic he hi
  simp_rw [avg_norm_eq (fun _ => hu) hf (Kuca.empirical_law _ _),rotation_error ν b hne] at s
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [Real.sqrt_sq_eq_abs,abs_norm,zero_pow (by decide : 2 ≠ 0),Real.sqrt_zero] using s.sqrt

theorem single_iff : SingleMap a ↔ Fourier a :=
  ⟨single_necessary,frantzikinakis_problem_one a⟩

end Dynamics.JointRotation.Sequences
