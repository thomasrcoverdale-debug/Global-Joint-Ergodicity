import Dynamics.JRotationPure
import Mathlib.MeasureTheory.Function.ContinuousMapDense

open Filter MeasureTheory Topology
noncomputable section
namespace Dynamics.JointRotation

variable {X : Type} [MeasurableSpace X] {μ : Measure X} {V : Equiv.Perm X}

theorem Eigen.const (μ : Measure X) (V : Equiv.Perm X) (c : ℂ) :
    Eigen μ V (fun _ => c) := by
  refine ⟨⟨measurable_const, ‖c‖, norm_nonneg _, fun _ => le_rfl⟩, 1, fun n => ?_⟩
  simp

theorem Eigen.mul {g k : X → ℂ} (h : Eigen μ V g) (h' : Eigen μ V k) :
    Eigen μ V (g*k) := by
  obtain ⟨⟨hg,C,hc,hC⟩,z,hz⟩ := h
  obtain ⟨⟨hk,D,hd,hD⟩,w,hw⟩ := h'
  refine ⟨⟨hg.mul hk,C*D,mul_nonneg hc hd,?_⟩,z*w,?_⟩
  · intro x
    rw [Pi.mul_apply,norm_mul]
    exact mul_le_mul (hC x) (hD x) (norm_nonneg _) hc
  · intro n
    filter_upwards [hz n,hw n] with x hx hy
    simp only [Pi.mul_apply,hx,hy,Circle.coe_mul,mul_zpow]
    ring

theorem Eigen.star {g : X → ℂ} (h : Eigen μ V g) : Eigen μ V (star g) := by
  obtain ⟨⟨hg,C,hc,hC⟩,z,hz⟩ := h
  refine ⟨⟨Complex.conjCLE.continuous.measurable.comp hg,C,hc,?_⟩,z⁻¹,?_⟩
  · intro x
    rw [Pi.star_apply,norm_star]
    exact hC x
  · intro n
    filter_upwards [hz n] with x hx
    change starRingEnd ℂ (g ((V ^ n) x)) = _ * starRingEnd ℂ (g x)
    rw [hx,map_mul,map_zpow₀,Circle.coe_inv_eq_conj]

theorem Poly.mul {g k : X → ℂ} (h : Poly μ V g) (h' : Poly μ V k) :
    Poly μ V (g*k) := by
  induction h with
  | atom h =>
    induction h' with
    | atom h' => exact .atom (h.mul h')
    | add _ _ i j => rw [mul_add]; exact .add i j
  | add _ _ i j => rw [add_mul]; exact .add i j

theorem Poly.conj {g : X → ℂ} (h : Poly μ V g) : Poly μ V (star g) := by
  induction h with
  | atom h => exact .atom h.star
  | add _ _ i j => rw [star_add]; exact .add i j

variable [TopologicalSpace X]

def trig (μ : Measure X) (V : Equiv.Perm X) : StarSubalgebra ℂ C(X,ℂ) where
  carrier := {g | Poly μ V g}
  mul_mem' hg hk := Poly.mul hg hk
  add_mem' hg hk := Poly.add hg hk
  algebraMap_mem' c := Poly.atom (Eigen.const μ V c)
  star_mem' hg := Poly.conj hg

/-- Point-separating continuous eigenfunctions give L¹ approximation of every
bounded measurable observable, by Stone-Weierstrass and regularity. -/
theorem approx_of_separates [CompactSpace X] [T2Space X] [BorelSpace X]
    [μ.WeaklyRegular] [IsProbabilityMeasure μ]
    (hs : (trig μ V).SeparatesPoints) {g : X → ℂ} (hg : BM g) : Approx μ V g := by
  refine ⟨hg, fun ε hε => ?_⟩
  obtain ⟨w,hw,hi⟩ := (hg.int (μ := μ)).exists_boundedContinuous_integral_sub_le
    (show 0 < ε / 2 by positivity)
  let G : C(X,ℂ) := ⟨w,w.continuous⟩
  have hd : G ∈ closure (trig μ V : Set C(X,ℂ)) := by
    rw [← StarSubalgebra.topologicalClosure_coe,
      ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _ hs]
    exact trivial
  obtain ⟨P,hP,hδ⟩ := Metric.mem_closure_iff.mp hd (ε / 2) (by positivity)
  refine ⟨P,hP,?_⟩
  have hbound (x : X) : ‖g x - P x‖ ≤ ‖g x - w x‖ + dist G P := by
    have hdist : ‖w x - P x‖ ≤ dist G P := by
      simpa [dist_eq_norm, G] using (ContinuousMap.dist_apply_le_dist (f := G) (g := P) x)
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add le_rfl hdist)
  have hint : Integrable (fun x => ‖g x - w x‖) μ := ((hg.int (μ := μ)).sub hi).norm
  have hq := integral_mono_of_nonneg (μ := μ) (f := fun x => ‖g x - P x‖)
    (ae_of_all μ (fun _ => norm_nonneg _))
    (hint.add (integrable_const (dist G P))) (ae_of_all μ hbound)
  simp only [Pi.add_apply,Pi.sub_apply] at hq
  rw [integral_add hint (integrable_const _)] at hq
  simp [integral_const] at hq
  exact hq.trans_lt ((add_lt_add_of_le_of_lt hw hδ).trans_eq (add_halves ε))

/-- Continuous coordinate eigenfunctions separate all distinct points of a
subgroup of a product of circles. -/
theorem coordinate_separation {κ : Type} (K : Subgroup (κ → Circle)) [MeasurableSpace K]
    [BorelSpace K] (ν : Measure K) (a : K) :
    (trig ν (MulAction.toPermHom K K a)).SeparatesPoints := by
  intro x y hxy
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (show x.val ≠ y.val from mt Subtype.ext hxy)
  have hc : Continuous (fun z : Circle => (z : ℂ)) := continuous_subtype_val
  let G : C(K,ℂ) := ⟨fun t => (t.val i : ℂ),
    hc.comp ((continuous_apply i).comp continuous_subtype_val)⟩
  have he : Eigen ν (MulAction.toPermHom K K a) G := by
    refine ⟨⟨G.continuous.measurable,1,zero_le_one,fun t => (Circle.norm_coe _).le⟩,
      a.val i,fun n => ae_of_all ν fun t => ?_⟩
    rw [perm_iter]
    change (↑(a.val i ^ n) : ℂ) * (t.val i : ℂ) = _
    rw [coe_pow]
    rfl
  exact ⟨_,⟨G, Poly.atom he, rfl⟩, Circle.coe_injective.ne hi⟩

theorem torus_approx {κ : Type} (K : Subgroup (κ → Circle)) [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (ν : Measure K) [ν.WeaklyRegular]
    [IsProbabilityMeasure ν] (a : K) {g : K → ℂ} (hg : BM g) :
    Approx ν (MulAction.toPermHom K K a) g :=
  approx_of_separates (coordinate_separation K ν a) hg

