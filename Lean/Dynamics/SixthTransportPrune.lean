import Dynamics.SixthTransportNames
import Dynamics.FifthTransport

/-! # Measurable pruning of a shared local list -/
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

open scoped ComplexConjugate
variable [IsMarkovKernel κ] [Countable N]

def withOne (I : Type) (L : N → Y → ℂ) (_ : I) : Option N → Y → ℂ
  | none => fun _ => 1
  | some n => L n

private theorem reverse_zero {σ : Measure Y} {a b : Y → ℂ}
    (h : (∫ y, ⟪a y,b y⟫_ℂ ∂σ) = 0) :
    (∫ y, ⟪b y,a y⟫_ℂ ∂σ) = 0 := by
  trans ∫ y, conj ⟪a y,b y⟫_ℂ ∂σ
  · exact integral_congr_ae (ae_of_all _ fun _ => (inner_conj_symm _ _).symm)
  rw [integral_conj,h,map_zero]

private theorem unit_self {σ : Measure Y} [IsProbabilityMeasure σ] {a : Y → ℂ}
    (h : ∀ y, ‖a y‖ = 1) : (∫ y, ⟪a y,a y⟫_ℂ ∂σ) = 1 := by
  trans ∫ _y, (1:ℂ) ∂σ
  · exact integral_congr_ae (ae_of_all _ fun y => by
      change ⟪a y,a y⟫_ℂ = 1
      rw [RCLike.inner_apply,Complex.mul_conj,Complex.normSq_eq_norm_sq,h]
      norm_num)
  simp

private theorem dot_meas {a b : Y → ℂ} (ha : Measurable a) (hb : Measurable b)
    (κ : Kernel U Y) : Measurable (fun t => ∫ y, ⟪a y,b y⟫_ℂ ∂κ t) := by
  have m : Measurable (fun y => ⟪a y,b y⟫_ℂ) := by
    simp only [RCLike.inner_apply]
    exact hb.mul (Complex.conjCLE.continuous.measurable.comp ha)
  exact (m.stronglyMeasurable.integral_kernel (κ := κ)).measurable

theorem prune_local (I : Type) {L : N → Y → ℂ} {E : N → Set U}
    (he : ∀ n, MeasurableSet (E n)) (hm : ∀ n, Measurable (L n))
    (hu : ∀ n y, ‖L n y‖ = 1)
    (pair : ∀ᵐ t ∂ν, ∀ n m, t ∈ E n → t ∈ E m →
      (∫ y, ⟪L n y,L m y⟫_ℂ ∂κ t) = 0 ∨ LineEq (κ t) (L m) (L n))
    (one : ∀ᵐ t ∂ν, ∀ n, t ∈ E n →
      (∫ y, ⟪(1:ℂ),L n y⟫_ℂ ∂κ t) = 0 ∨ LineEq (κ t) (L n) (fun _ => 1)) :
    ∃ D : N → Set U, (∀ n, MeasurableSet (D n)) ∧ (∀ n, D n ⊆ E n) ∧
      OrthList ν κ D (withOne I L) ∧
      ∀ᵐ t ∂ν, ∀ n, t ∈ E n → LineEq (κ t) (L n) (fun _ => 1) ∨
        ∃ m, t ∈ D m ∧ LineEq (κ t) (L n) (L m) := by
  obtain ⟨r,hr⟩ := Countable.exists_injective_nat N
  let D := fun n => E n ∩ {t | (∫ y, ⟪(1:ℂ),L n y⟫_ℂ ∂κ t) = 0} ∩
    {t | ∀ l, r l < r n → t ∈ E l → (∫ y, ⟪L l y,L n y⟫_ℂ ∂κ t) = 0}
  have md (n) : MeasurableSet (D n) := by
    refine ((he n).inter (measurableSet_eq_fun
      (dot_meas (a := fun _ => 1) measurable_const (hm n) κ) measurable_const)).inter ?_
    rw [Set.setOf_forall]
    refine MeasurableSet.iInter fun l => ?_
    by_cases h : r l < r n
    · simp only [h,true_implies]
      simp only [imp_iff_not_or,Set.setOf_or]
      exact (he l).compl.union (measurableSet_eq_fun (dot_meas (hm l) (hm n) κ) measurable_const)
    · simp [h]
  refine ⟨D,md,fun n t ht => ht.1.1,⟨?_,fun _ => rfl,?_⟩,?_⟩
  · rintro i (_|n)
    · exact ⟨measurable_const,1,zero_le_one,fun _ => norm_one.le⟩
    · exact ⟨hm n,1,zero_le_one,fun y => (hu n y).le⟩
  · refine ae_of_all _ fun t i n m hn hm => ?_
    cases n with
    | none =>
      cases m with
      | none => exact unit_self (σ := κ t) (a := fun _ => 1) (fun _ => norm_one)
      | some m =>
        rw [if_neg (by simp)]
        exact hm.1.2
    | some n =>
      cases m with
      | none =>
        rw [if_neg (by simp)]
        exact reverse_zero (a := fun _ => 1) (b := L n) hn.1.2
      | some m =>
        by_cases e : n = m
        · subst m
          rw [if_pos rfl]
          exact unit_self (hu n)
        rw [if_neg (by simpa using e)]
        rcases lt_or_gt_of_ne (hr.ne e) with h | h
        · exact hm.2 n h hn.1.1
        · exact reverse_zero (a := L m) (b := L n) (hn.2 m h hm.1.1)
  · filter_upwards [pair,one] with t ht h1
    intro n
    induction n using (measure r).wf.induction with
    | h n ih =>
      intro hn
      rcases h1 n hn with h | h
      · by_cases g : ∀ l, r l < r n → t ∈ E l → (∫ y, ⟪L l y,L n y⟫_ℂ ∂κ t) = 0
        · exact Or.inr ⟨n,⟨⟨hn,h⟩,g⟩,LineEq.refl⟩
        push_neg at g
        obtain ⟨m,lt,hm,ne⟩ := g
        have eq := (ht m n hm hn).resolve_left ne
        rcases ih m lt hm with a | ⟨l,hl,h'⟩
        · exact Or.inl (eq.trans a)
        · exact Or.inr ⟨l,hl,eq.trans h'⟩
      · exact Or.inl h
end Dynamics.JointRotation.Join.Profiles
