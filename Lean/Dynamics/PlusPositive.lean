import Dynamics.SixthLocalNames

/-! # Positive mass in one position propagates a dichotomy to the whole domain -/
open MeasureTheory ProbabilityTheory Filter
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Saturation.Inverse.Ordered.Axis
open Plane Plane.Shared LocalChart Profiles
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 2100
set_option synthInstance.maxHeartbeats 180000

variable {I : Type} {S : Scheme} {D : Layout S I}
  (B : Obj D) [Nonempty (B.val.base.L 0).X] [Nonempty (B.val.base.L 1).X]
  {u : (B.val.base.L 0).X → ℕ → Bool}
  {L : Index D.support → (B.val.base.L 0).X → ℂ}
  {F : Index D.support → Set (ℕ → Bool)}
  {E : Index D.support → Set (B.val.base.L 1).X}
  {W : D.support → Index D.support → Set (B.val.base.L 1).X}

theorem positive_propagation
    (hu : FactorCode (B.val.base.L 0).μ (B.val.base.L 0).H u)
    (h : labels B u L F E W) (i : D.support) (n : Index D.support)
    (g : (B.val.base.L 1).X → ENNReal) (mg : Measurable g)
    (prop : ∀ᵐ t ∂(B.val.base.L 0).μ.map u,
      ∀ᵐ p ∂cells (B.val.base.L 1).μ (lower B n.1 u) t,
      ∀ᵐ q ∂cells (B.val.base.L 1).μ (lower B i u) t,
        Appears (joint B 0 p) n.1 (cells (B.val.base.L 0).μ u t) (L n) →
          g q = 0 ∨ g q = 1) :
    ∀ᵐ q ∂(B.val.base.L 1).μ, lower B i u q ∈ F n → g q = 0 ∨ g q = 1 := by
  have mu : Measurable u := hu.measurable.mono hu.le le_rfl
  have mp : MeasurePreserving (lower B i u) (B.val.base.L 1).μ ((B.val.base.L 0).μ.map u) :=
    (show MeasurePreserving u (B.val.base.L 0).μ ((B.val.base.L 0).μ.map u) from
      ⟨mu,rfl⟩).comp (B.val.base.preserve (D.last 0 i))
  have mix := cells.mixture (η := (B.val.base.L 1).μ) mp.measurable
  have read := cells.read (η := (B.val.base.L 1).μ) mp.measurable
  rw [mp.map_eq] at mix read
  have me : MeasurableSet {q | lower B i u q ∈ F n → g q = 0 ∨ g q = 1} := by
    simp only [imp_iff_not_or]
    exact (mp.measurable (h.1.domain n)).compl.union
      ((mg (measurableSet_singleton 0)).union (mg (measurableSet_singleton 1)))
  rw [mix,Measure.comp_eq_comp_const_apply]
  apply Kernel.ae_comp_of_ae_ae me
  change ∀ᵐ t ∂(B.val.base.L 0).μ.map u,
    ∀ᵐ q ∂cells (B.val.base.L 1).μ (lower B i u) t,
      lower B i u q ∈ F n → g q = 0 ∨ g q = 1
  filter_upwards [h.1.occ n,prop,read] with t occ dich rt
  by_cases ht : t ∈ F n
  · obtain ⟨p,hp,op,dp⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      (h.1.positive n t ht).ne' (ae_restrict_of_ae (occ.and dich))
    exact dp.mono fun _ dq _ => dq (op hp)
  · filter_upwards [rt] with q hq hmem
    exact (ht (hq ▸ hmem)).elim

end Dynamics.JointRotation.Join.Saturation.Inverse.Ordered.Axis
