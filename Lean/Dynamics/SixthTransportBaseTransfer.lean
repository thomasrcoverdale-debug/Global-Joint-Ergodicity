import Dynamics.SixthTransportAtBase

/-! # Transfer global names to almost every earlier base -/
open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join
open Plane.Shared Saturation Saturation.Inverse Saturation.Inverse.Ordered Ordered Ordered.Regression
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1536
attribute [local instance high] Ordered.labelMeas Ordered.labelBorel Ordered.labelCompact Ordered.labelMetric
variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X}
  [IsProbabilityMeasure μ] {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ}
open Profiles
open scoped InnerProductSpace
namespace Obstruction
variable {o : Obstruction μ U ρ} [CompactSpace (Metric.closedBall (0:ℂ) o.R)]
  (A : Data μ U ρ (encode U o.hb) o.u o.s)
  (B : Obj A.layout)
variable {d : (B.val.base.L 0).X → ℕ → Bool}

/-- No measurability assumption on the predicate of a parameter is required. -/
theorem transfer_bottom (hd : FactorCode (B.val.base.L 0).μ (B.val.base.L 0).H d)
    {p : (ℕ → Bool) → Prop} (h : ∀ᵐ t ∂(B.val.base.L 0).μ.map d, p t) :
    ∀ᵐ z ∂(B.val.base.L 1).μ, ∀ᵐ t ∂(A.bottom B z).map d, p t := by
  have hm : Measurable d := hd.measurable.mono hd.le le_rfl
  have hp := ae_inside (B.val.sub 0) (ae_of_ae_map hm.aemeasurable h)
  filter_upwards [(B.val.base.preserve (A.layout.last 0 A.ref)).quasiMeasurePreserving.ae hp] with z hz
  exact lift_ae_on_code hm hz

variable [Nonempty (B.val.base.L 0).X]
  {J : Type} [Countable J] {P : J → Set (B.val.base.L 1).X}
  {χ : o.s → J → (B.val.base.L 0).X → ℂ}

theorem names_transfer (hd : FactorCode (B.val.base.L 0).μ (B.val.base.L 0).H d)
    (hP : ∀ j, MeasurableSet (P j)) (bm : ∀ i j, BM (χ i j))
    (ident : ∀ i, ∃ j, P j = Set.univ ∧ χ i j = fun _ => 1)
    (orth : ∀ i j l, j ≠ l → ∀ᵐ t ∂(B.val.base.L 0).μ.map d,
      (∫ y, ⟪χ i j y,χ i l y⟫_ℂ ∂cells (B.val.base.L 0).μ d t) = 0)
    (normal : ∀ i j, ∀ᵐ t ∂(B.val.base.L 0).μ.map d,
      (∀ᵐ y ∂cells (B.val.base.L 0).μ d t, χ i j y = 0) ∨
      (∫ y, ⟪χ i j y,χ i j y⟫_ℂ ∂cells (B.val.base.L 0).μ d t) = 1)
    (named : ∀ᵐ w ∂(B.val.base.L 1).μ,
      NamedAt (cells (B.val.base.L 0).μ d) (joint B 0)
        (fun i => d ∘ (fun z => slots B 0 z i)) (A.globalLaw B 1) P χ w) :
    ∀ᵐ z ∂(B.val.base.L 1).μ, NamesOver A B d z P χ := by
  have ho : ∀ᵐ z ∂(B.val.base.L 1).μ, ∀ i j l, j ≠ l → ∀ᵐ t ∂(A.bottom B z).map d,
      (∫ y, ⟪χ i j y,χ i l y⟫_ℂ ∂cells (B.val.base.L 0).μ d t) = 0 := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ae_all_iff.mpr fun l => ?_
    by_cases neq : j ≠ l
    · exact (transfer_bottom A B hd (orth i j l neq)).mono fun _ h _ => h
    · exact ae_of_all _ fun _ h => (neq h).elim
  have hn := ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => transfer_bottom A B hd (normal i j)
  filter_upwards [ho,hn,ae_inside (Field.sub B.val (A.layout.earlier 0)) named] with z h1 h2 h3
  exact ⟨hP,bm,ident,h1,h2,(ae_robust_profiles (baseFibre A B z) P).and h3⟩

end Obstruction
end Dynamics.JointRotation.Join
