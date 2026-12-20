import Dynamics.AdvanceLabelsState
import Mathlib.Data.Int.Interval

/-! # Selecting actual reference times by a finite grid

The reference shifts can be a single retained layout. Color times by
residue and by the boxes containing their fractional parts. All time
differences within a color lie in the return strip. This applies in
dimension zero and to negative times as well.
-/
noncomputable section
open MeasureTheory
open scoped Classical
namespace Dynamics.Joint.Strip.Labels

private theorem box_close {x y r : ℝ} (hr : 0 < r) (h : ⌊x/r⌋ = ⌊y/r⌋) :
    |x - y| < r := by
  have hx := Int.floor_le (x/r)
  have hy := Int.floor_le (y/r)
  have hx' := Int.lt_floor_add_one (x/r)
  have hy' := Int.lt_floor_add_one (y/r)
  rw [h] at hx hx'
  rw [le_div_iff₀ hr] at hx hy
  rw [div_lt_iff₀ hr] at hx' hy'
  rw [abs_lt]
  constructor <;> linarith

/-- One grid, valid for every pair of times in the same color. -/
theorem strip_colors {I : Type} [Fintype I] (θ : I → ℝ) {r : ℝ} (hr : 0 < r)
    {q : ℤ} (hq : 0 < q) :
    ∃ (A : Type) (_ : Fintype A) (color : ℤ → A),
      ∀ n d, color n = color d → ∃ v : Lattice I,
        n = d + q*v.1 ∧ ‖stripMap θ v‖ < r := by
  let res (n : ℤ) : Finset.Ico (0:ℤ) q :=
    ⟨n%q,Finset.mem_Ico.mpr ⟨Int.emod_nonneg n hq.ne',Int.emod_lt_of_pos n hq⟩⟩
  let box (t : ℝ) : Finset.Icc (0:ℤ) ⌊1/r⌋ :=
    ⟨⌊Int.fract t / r⌋,Finset.mem_Icc.mpr
      ⟨Int.floor_nonneg.mpr (div_nonneg (Int.fract_nonneg _) hr.le),
       Int.floor_mono (div_le_div_of_nonneg_right (Int.fract_lt_one _).le hr.le)⟩⟩
  let y (n : ℤ) (i : I) : ℝ := ((n/q:ℤ):ℝ) * θ i
  refine ⟨(Finset.Ico (0:ℤ) q) × (I → (Finset.Icc (0:ℤ) ⌊1/r⌋)),inferInstance,
    fun n => (res n,fun i => box (y n i)),?_⟩
  intro n d h
  have resEq : n % q = d % q := congrArg (fun x => x.1.val) h
  refine ⟨(n/q-d/q,fun i => ⌊y n i⌋ - ⌊y d i⌋),?_,?_⟩
  · dsimp only
    rw [mul_sub]
    have hn := Int.emod_add_ediv n q
    have hd := Int.emod_add_ediv d q
    omega
  · apply (pi_norm_lt_iff hr).mpr
    intro i
    rw [Real.norm_eq_abs]
    have he : ⌊Int.fract (y n i) / r⌋ = ⌊Int.fract (y d i) / r⌋ :=
      congrArg (fun x => (x.2 i).val) h
    convert box_close hr he using 2
    simp only [stripMap,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Int.cast_sub,Int.fract,y]
    ring

namespace Setting
variable {J U : Type} [Fintype J] (D : Setting J U)

/-- Keep all data except the reference times. -/
def rebase (d : J → ℤ) : Setting J U := { D with C := {D.C with d := d} }

/-- The reference times and the strip conditions have disappeared
from the input. Only the observations at the actual times occur. -/
def Sample (u : U) (n : J → ℤ) : Prop :=
  (∀ j, D.patch j (D.T j (n j) u)) ∧
  0 < D.f (D.T D.i (n D.i) u) ∧
  ∃ a : D.I u, ∃ l : J → D.I u, D.name u a = D.anchor u ∧
    (∀ j, D.S j (n j) +ᵥ D.name u (l j) = D.b j (D.T j (n j) u)) ∧
    a + ∑ j, l j = 0

theorem classes :
    ∃ (A : Type) (_ : Fintype A) (color : (J → ℤ) → A),
      ∀ n d, color n = color d → ∀ u, D.Sample u n → D.Sample u d →
        (D.rebase d).Retained u n := by
  choose A fin color good using fun j => strip_colors (D.C.θ j) (D.hr j) (D.C.pos j)
  letI : ∀ j, Fintype (A j) := fin
  refine ⟨(∀ j, A j),inferInstance,fun n j => color j (n j),?_⟩
  intro n d h u hn hd
  choose v he hv using fun j => good j (n j) (d j) (congrFun h j)
  exact ⟨v,he,hv,hd.1,hn⟩

variable [MeasurableSpace U] (μ : Measure U)

omit [Fintype J] in
theorem rebase_geo (d : J → ℤ) (h : D.Geometry μ) : (D.rebase d).Geometry μ := by
  refine ⟨h.mp,h.add,?_⟩
  filter_upwards [h.good] with u hu
  exact ⟨hu.coord,hu.shift,hu.correct⟩

omit [Fintype J] in
theorem rebase_mark (d : J → ℤ) (h : D.MarkedInput μ) : (D.rebase d).MarkedInput μ := by
  cases h with
  | mk z mz inside mf nf M bf a piece ν F g hM mF bF mg bg sq bound move =>
    exact .mk z mz inside mf nf M bf a piece ν F g hM mF bF mg bg sq bound move

/-- A single finite coloring works before selecting any state. Within
each nonempty color the first reference layout can be chosen arbitrarily
and afterwards, since the conull set works for every integer shift. -/
theorem ae_sample_colors [IsProbabilityMeasure μ] {X : Type} (time : X → J → ℤ)
    (geo : D.Geometry μ) (mark : D.MarkedInput μ) :
    ∃ (A : Type) (_ : Fintype A) (color : X → A), ∀ᵐ u ∂μ, ∀ a, ∀ support : Set X,
      support.Nonempty → (∀ x ∈ support, color x = a ∧ D.Sample u (time x)) →
      RotationData time support := by
  obtain ⟨A,fin,color,good⟩ := D.classes
  refine ⟨A,fin,fun x => color (time x),?_⟩
  have all := ae_all_iff.mpr fun d => (D.rebase d).ae_rotation_data μ time
    (D.rebase_geo μ d geo) (D.rebase_mark μ d mark)
  filter_upwards [all] with u hu a support hs sample
  obtain ⟨x,hx⟩ := hs
  refine hu (time x) support ⟨x,hx⟩ ?_
  intro y hy
  exact good _ _ ((sample y hy).1.trans (sample x hx).1.symm) _ (sample y hy).2 (sample x hx).2

end Setting
end Dynamics.Joint.Strip.Labels
