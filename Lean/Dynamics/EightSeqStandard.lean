import Dynamics.EightSeq

/-! # Standard Borel tests and the common rotation witness
The implication to Fourier cancellation needs only a closed subgroup
of a finite torus, with every slot using the same ergodic translation. -/
open Filter MeasureTheory Topology Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Sequences
open Diagonal Convergence
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1800

variable {ι : Type} [Fintype ι] (a : ι → ℕ → ℤ)

def StandardCommuting : Prop :=
  ∀ {Y : Type} [MeasurableSpace Y] [StandardBorelSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
    (V : ι → Equiv.Perm Y), (∀ i, Ergodic (V i) ν) →
    (∀ i, Measurable ⇑(V i)⁻¹) → (∀ i j, Commute (V i) (V j)) →
    ∀ F : ι → Y → ℂ, (∀ i, EssentialTest ν (F i)) → NormLimit a ν V F

def StandardSingleMap : Prop :=
  ∀ {Y : Type} [MeasurableSpace Y] [StandardBorelSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
    (V : Equiv.Perm Y), Ergodic V ν → Measurable ⇑V⁻¹ →
    ∀ F : ι → Y → ℂ, (∀ i, EssentialTest ν (F i)) → NormLimit a ν (fun _ => V) F

def CyclicTests : Prop :=
  ∀ (K : Subgroup (ι → Circle)) [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (ν : Measure K) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] (b : K),
    Ergodic (MulAction.toPermHom K K b) ν → Measurable ⇑(MulAction.toPermHom K K b)⁻¹ →
    ∀ F : ι → K → ℂ, (∀ i, EssentialTest ν (F i)) →
      NormLimit a ν (fun _ => MulAction.toPermHom K K b) F

def CoordinateTests : Prop :=
  ∀ (K : Subgroup (ι → Circle)) [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (ν : Measure K) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] (b : K),
    Ergodic (MulAction.toPermHom K K b) ν → Measurable ⇑(MulAction.toPermHom K K b)⁻¹ →
    NormLimit a ν (fun _ => MulAction.toPermHom K K b) (fun i y => (y.val i : ℂ))

theorem Commuting.standard {a : ι → ℕ → ℤ} (h : Commuting a) : StandardCommuting a := by
  intro Y _ _ ν _ V erg inv co F hf
  exact h ν V erg inv co F hf

theorem StandardCommuting.single {a : ι → ℕ → ℤ} (h : StandardCommuting a) :
    StandardSingleMap a := by
  intro Y _ _ ν _ V he hi F hf
  exact h ν (fun _ => V) (fun _ => he) (fun _ => hi) (fun _ _ => Commute.refl _) F hf

theorem StandardSingleMap.cyclic {a : ι → ℕ → ℤ} (h : StandardSingleMap a) :
    CyclicTests a := by
  intro K _ _ _ ν _ _ b he hi F hf
  exact h ν _ he hi F hf

theorem coordinate_necessary {a : ι → ℕ → ℤ} (h : CoordinateTests a) : Fourier a := by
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
  have t := (norm_iff a).mp (h K ν b he hi)
  have s := (tendsto_iff_norm_sub_tendsto_zero.mp t).pow 2
  have hu := Pres.of_ergodic he hi
  simp_rw [avg_norm_eq (fun _ => hu) hf (Kuca.empirical_law _ _),rotation_error ν b hne] at s
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [Real.sqrt_sq_eq_abs,abs_norm,zero_pow (by decide : 2 ≠ 0),Real.sqrt_zero] using s.sqrt

theorem cyclic_necessary {a : ι → ℕ → ℤ} (h : CyclicTests a) : Fourier a := by
  apply coordinate_necessary
  intro K _ _ _ ν _ _ b he hi
  refine h K ν b he hi _ (fun i => ?_)
  have hc : Continuous (fun z : Circle => (z : ℂ)) := continuous_subtype_val
  exact BM.essential ⟨(hc.comp ((continuous_apply i).comp continuous_subtype_val)).measurable,
    1,zero_le_one,fun _ => (Circle.norm_coe _).le⟩

theorem kuca_standard : StandardCommuting a ↔ Fourier a :=
  ⟨fun h => cyclic_necessary (StandardSingleMap.cyclic (StandardCommuting.single h)),
    fun h => Commuting.standard ((kuca_problem_one a).mpr h)⟩

theorem single_standard : StandardSingleMap a ↔ Fourier a :=
  ⟨fun h => cyclic_necessary (StandardSingleMap.cyclic h),
    fun h => StandardCommuting.single ((kuca_standard a).mpr h)⟩

theorem cyclic_iff : CyclicTests a ↔ Fourier a :=
  ⟨cyclic_necessary,fun h => StandardSingleMap.cyclic ((single_standard a).mpr h)⟩

end Dynamics.JointRotation.Sequences
