import Dynamics.SixthLattice

/-! # Optional fixed anchor in the label relation of Theorem D
The anchor is a scalar multiple of a fibre line on each typical parameter.
The scalar, the line, and its name can vary with the parameter. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset Topology
open scoped Classical ComplexConjugate
namespace Dynamics.JointRotation.Join
open Dynamics.Joint.Strip
open Dynamics.Joint.Strip.Labels
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 950000

variable {J U Y X : Type} [Fintype J] [MeasurableSpace Y] [MeasurableSpace U]
    {μ : Measure U} [IsProbabilityMeasure μ]
    {η : Measure Y} [IsProbabilityMeasure η] {κ : Kernel U Y} [IsMarkovKernel κ]

theorem conditional_anchor_bound (decomp : η = κ ∘ₘ μ) (φ : Y → ℂ) (hφ : BM φ)
    (ψ : J → Y → ℂ) (hψ : ∀ j, BM (ψ j)) (T : X → J → Y → Y)
    (hT : ∀ t j, Measurable (T t j)) :
    let H := fun t y => φ y * ∏ j, ψ j (T t j y)
    let E := fun t => {v | (∫ y, H t y ∂κ v) ≠ 0}
    (∀ t, MeasurableSet (E t)) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ t, ‖∫ y, H t y ∂η‖ ≤ C * μ.real (E t) := by
  let F : Option J → Y → ℂ := fun j => j.elim φ ψ
  let S : X → Option J → Y → Y := fun t j => j.elim id (T t)
  have hf : ∀ j, BM (F j) := by
    rintro (_ | j)
    · exact hφ
    · exact hψ j
  have hs : ∀ t j, Measurable (S t j) := by
    rintro t (_ | j)
    · exact measurable_id
    · exact hT t j
  have h := conditional_product_bound decomp F hf S hs
  simp only [Fintype.prod_option] at h
  exact h

namespace FibreTransport
variable {D : Setting J U} {u : Y → U} {χ f : J → Y → ℂ} {R : J → ℤ → Y ≃ᵐ Y}
    (d : FibreTransport D μ κ u χ f R)

def Anchor (φ : Y → ℂ) (a : ∀ v, D.I v) : Prop :=
  ∀ᵐ v ∂μ, ∃ z : ℂ, ∀ᵐ y ∂κ v, φ y = z * d.rep v (a v) y

omit [Fintype J] [IsProbabilityMeasure μ] [IsMarkovKernel κ] in
theorem no_anchor : d.Anchor (fun _ => 1) (fun _ => 0) := by
  filter_upwards [d.unit] with v hv
  refine ⟨1,?_⟩
  filter_upwards [hv] with y hy
  rw [hy,one_mul]

omit [IsProbabilityMeasure μ] [IsMarkovKernel κ] in
theorem anchored_event (pres : ∀ j n, MeasurePreserving (D.T j n) μ μ)
    {φ : Y → ℂ} {a : ∀ v, D.I v} (ha : d.Anchor φ a) (t : J → ℤ) :
    ∀ᵐ v ∂μ, (∫ y, φ y * ∏ j, lineProjection κ u (χ j) (f j) (R j (t j) y) ∂κ v) ≠ 0 →
      (∀ j, lineCoefficient κ (χ j) (f j) (D.T j (t j) v) ≠ 0) ∧
      ∃ l : J → D.I v, (∀ j, D.S j (t j) +ᵥ D.name v (l j) = D.b j (D.T j (t j) v)) ∧
        a v + ∑ j, l j = 0 := by
  filter_upwards [ha,d.unit,d.mul,d.center,ae_all_iff.mpr fun j => d.pullback pres j (t j)]
    with v hφ ho hm hc hp hn
  have active (j) : lineCoefficient κ (χ j) (f j) (D.T j (t j) v) ≠ 0 := by
    intro hz
    apply hn
    apply integral_eq_zero_of_ae
    filter_upwards [(hp j).1 hz] with y hy
    exact mul_eq_zero_of_right _ (prod_eq_zero (mem_univ j) hy)
  choose l hl hs using fun j => (hp j).2 (active j)
  refine ⟨active,l,hl,?_⟩
  let l' := fun j : Option J => j.elim (a v) l
  let F := fun j : Option J => j.elim φ
    (fun k y => lineProjection κ u (χ k) (f k) (R k (t k) y))
  have scalar : ∀ j, ∃ z : ℂ, ∀ᵐ y ∂κ v, F j y = z * d.rep v (l' j) y := by
    rintro (_ | j)
    · exact hφ
    · exact hs j
  have nn : (∫ y, ∏ j, F j y ∂κ v) ≠ 0 := by
    simp only [Fintype.prod_option]
    exact hn
  have hz := sum_zero_of_scalar_product (κ v) (d.rep v) ho hm hc l' F scalar nn
  rw [Fintype.sum_option] at hz
  exact hz

end FibreTransport
end Dynamics.JointRotation.Join
