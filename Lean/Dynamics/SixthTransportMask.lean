import Dynamics.FourthLines
import Dynamics.AdvanceSquareSelection

/-! # Restricting a local orthogonal family to disjoint profile domains -/
open MeasureTheory ProbabilityTheory Filter
open scoped Classical InnerProductSpace
noncomputable section
namespace Dynamics.JointRotation.Join.Profiles
open Plane.Shared
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 1536
variable {I N U B Q J Y : Type} [MeasurableSpace U] [MeasurableSpace B]
  [MeasurableSpace Q] [MeasurableSpace Y] {ν : Measure U}
  {ρ : Measure B}
  {κ : Kernel U Y} {u : Y → U}
  {φ : I → Option N → Y → ℂ} {D : N → Set U}


def domain (D : N → Set U) : Option N → Set U
  | none => Set.univ
  | some n => D n

structure OrthList (ν : Measure U) (κ : Kernel U Y)
    (D : N → Set U) (φ : I → Option N → Y → ℂ) : Prop where
  bm : ∀ i n, BM (φ i n)
  one : ∀ i, φ i none = fun _ => 1
  laws : ∀ᵐ t ∂ν, ∀ i n m, t ∈ domain D n → t ∈ domain D m →
    (∫ y, ⟪φ i n y,φ i m y⟫_ℂ ∂κ t) = if n = m then 1 else 0

def cut (u : Y → U) (φ : I → Option N → Y → ℂ)
    (A : J → Set U) (idx : J → N) (slot : J → I) (i : I) : Option J → Y → ℂ
  | none => φ i none
  | some j => if slot j = i then (u ⁻¹' A j).indicator (φ i (some (idx j))) else fun _ => 0

def live (A : J → Set U) (slot : J → I) (i : I) (t : U) : Option J → Prop
  | none => True
  | some j => slot j = i ∧ t ∈ A j

variable {A : J → Set U} {idx : J → N} {slot : J → I}

theorem cut_bm (hu : Measurable u) (hφ : ∀ i n, BM (φ i n)) (ha : ∀ j, MeasurableSet (A j)) :
    ∀ i j, BM (cut u φ A idx slot i j) := by
  rintro i (_|j)
  · exact hφ _ _
  simp only [cut]
  split
  · obtain ⟨m,C,b,h⟩ := hφ i (some (idx j))
    refine ⟨m.indicator (hu (ha j)),C,b,fun y => ?_⟩
    by_cases e : y ∈ u ⁻¹' A j
    · simpa only [Set.indicator_of_mem e] using h y
    · simpa only [Set.indicator_of_not_mem e,norm_zero] using b
  · exact ⟨measurable_const,0,le_rfl,fun _ => by simp⟩

theorem cut_section {t : U} (read : ∀ᵐ y ∂κ t, u y = t) (i : I) (j : Option J) :
    cut u φ A idx slot i j =ᵐ[κ t] if live A slot i t j then φ i (j.map idx) else fun _ => 0 := by
  filter_upwards [read] with y hy
  cases j with
  | none => simp [cut,live]
  | some j =>
    by_cases hi : slot j = i
    · by_cases ha : t ∈ A j <;> simp [cut,live,hi,Set.indicator,hy,ha]
    · simp [cut,live,hi]

omit [MeasurableSpace U] in
theorem cut_valid {t : U} (hd : ∀ j, A j ⊆ D (idx j))
    {i : I} {j : Option J} (hj : live A slot i t j) :
    t ∈ domain D (j.map idx) := by
  cases j with
  | none => trivial
  | some j => exact hd j hj.2

omit [MeasurableSpace U] in
theorem cut_unique {t : U} (hd : ∀ j, A j ⊆ D (idx j))
    (pick : ∀ n, t ∈ D n → ∀ i, ∃! j, idx j = n ∧ slot j = i ∧ t ∈ A j)
    {i : I} {j l : Option J} (hj : live A slot i t j) (hl : live A slot i t l)
    (eq : j.map idx = l.map idx) : j = l := by
  cases j <;> cases l <;> simp at eq ⊢
  rename_i j l
  exact (pick (idx l) (hd l hl.2) i).unique ⟨eq,hj⟩ ⟨rfl,hl⟩


theorem cut_properties (hφ : OrthList ν κ D φ) (read : ∀ᵐ t ∂ν, ∀ᵐ y ∂κ t, u y = t)
    (hd : ∀ j, A j ⊆ D (idx j))
    (pick : ∀ᵐ t ∂ν, ∀ n, t ∈ D n → ∀ i, ∃! j, idx j = n ∧ slot j = i ∧ t ∈ A j) :
    let χ := cut u φ A idx slot
    ∀ᵐ t ∂ν, (∀ i j l, j ≠ l → (∫ y, ⟪χ i j y,χ i l y⟫_ℂ ∂κ t) = 0) ∧
      ∀ i j, (∀ᵐ y ∂κ t, χ i j y = 0) ∨ (∫ y, ⟪χ i j y,χ i j y⟫_ℂ ∂κ t) = 1 := by
  let χ := cut u φ A idx slot
  filter_upwards [hφ.laws,read,pick] with t ht hr hp
  have eq (i j l) : (∫ y, ⟪χ i j y,χ i l y⟫_ℂ ∂κ t) =
      ∫ y, ⟪(if live A slot i t j then φ i (j.map idx) else fun _ => 0) y,
        (if live A slot i t l then φ i (l.map idx) else fun _ => 0) y⟫_ℂ ∂κ t := by
    apply integral_congr_ae
    filter_upwards [cut_section (φ := φ) (A := A) (idx := idx) (slot := slot) hr i j,
      cut_section (φ := φ) (A := A) (idx := idx) (slot := slot) hr i l] with y hj hl
    unfold χ
    rw [hj,hl]
  constructor
  · intro i j l ne
    rw [eq]
    by_cases hj : live A slot i t j
    · by_cases hl : live A slot i t l
      · rw [if_pos hj,if_pos hl,ht _ _ _ (cut_valid hd hj) (cut_valid hd hl),
          if_neg (fun e => ne (cut_unique hd hp hj hl e))]
      · simp [hl]
    · simp [hj]
  · intro i j
    by_cases hj : live A slot i t j
    · right
      rw [eq,if_pos hj,ht _ _ _ (cut_valid hd hj) (cut_valid hd hj),if_pos rfl]
    · left
      have e := cut_section (φ := φ) (A := A) (idx := idx) (slot := slot) hr i j
      rw [if_neg hj] at e
      exact e

end Dynamics.JointRotation.Join.Profiles
