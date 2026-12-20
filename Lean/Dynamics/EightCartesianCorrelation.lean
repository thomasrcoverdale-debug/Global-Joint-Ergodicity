import Dynamics.EightCartesianReduction

/-! # The Cartesian product correlation
Track a phase off the currently integrated slots. It records the frequencies
introduced by one-slot eigenfunction approximations. -/
open Filter MeasureTheory Topology Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation.Cartesian
open Diagonal
set_option maxHeartbeats 1700000

variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {ρ : ℕ → Times ι → ℝ} {U : ι → Equiv.Perm X}

theorem corr_limit (hl : ∀ n, Law (ρ n)) (ac : SubsequenceAC ρ)
    (he : ∀ i, Ergodic (U i) μ) (hi : ∀ i, Measurable ⇑(U i)⁻¹)
    (co : ∀ i j, Commute (U i) (U j)) (hc : CancelsOn (eigenProduct μ U) ρ)
    (f : ι → X → ℂ) (hf : ∀ i, BM (f i)) :
    Tendsto (fun n => expect (ρ n) (fun t => ∏ i,
      ∫ x, f i ((U i ^ t i) x) * conj (f i x) ∂μ)) atTop
      (𝓝 ((∏ i, ∫ x, f i x ∂μ) * conj (∏ i, ∫ x, f i x ∂μ))) := by
  let p := fun i => point μ (U i) (f i) (f i)
  let a := fun i => ∫ x, f i x ∂μ
  have hu i := Pres.of_ergodic (he i) (hi i)
  choose B hb bf using fun i => (hf i).2
  have step (s : Finset ι) (θ : ι → Circle) (hθ : θ ∈ eigenProduct μ U)
      (hz : ∀ j ∈ s, θ j = 1) :
      Tendsto (fun n => expect (ρ n) (fun t => phase θ t * ∏ j ∈ s, p j (t j))) atTop
        (𝓝 (if θ = 1 then ∏ j ∈ s, a j * conj (a j) else 0)) := by
    induction s using Finset.induction_on generalizing θ with
    | empty =>
      simp only [prod_empty,mul_one]
      change Tendsto (fun n => fourier (ρ n) θ) _ _
      by_cases e : θ = 1
      · subst θ
        simp only [if_true,fun n => (hl n).fourier_one]
        exact tendsto_const_nhds
      · rw [if_neg e]
        exact hc θ hθ e
    | @insert i s hi' ih =>
      have one := hz i (mem_insert_self _ _)
      let w := fun t : Times ι => phase θ t * ∏ j ∈ s, p j (t j)
      let D := fun j => B j * ∫ x, ‖f j x‖ ∂μ
      have d : 0 ≤ ∏ j ∈ s, D j := prod_nonneg fun j _ =>
        mul_nonneg (hb j) (integral_nonneg fun _ => norm_nonneg _)
      have hw (m) : ‖w m‖ ≤ ∏ j ∈ s, D j := by
        simp only [w,norm_mul,phase_norm,one_mul,norm_prod]
        exact prod_le_prod (fun _ _ => norm_nonneg _)
          (fun j _ => point_le (hu j) (bf j) (hf j) _)
      let c := if θ = 1 then ∏ j ∈ s, a j * conj (a j) else 0
      have test (z) (hm : z ∈ eigenSet μ (U i)) :
          Tendsto (fun n => expect (ρ n) (fun t => w t * (z : ℂ) ^ t i))
            atTop (𝓝 (if z = 1 then c else 0)) := by
        let η := fun j => if j = i then z else θ j
        have mem : η ∈ eigenProduct μ U := by
          intro j
          by_cases hj : j = i
          · subst j
            simpa [η] using hm
          · simpa [η,hj] using hθ j
        have zero (j) (hj : j ∈ s) : η j = 1 := by
          have ne : j ≠ i := fun e => hi' (e ▸ hj)
          simp [η,ne,hz j (mem_insert_of_mem hj)]
        have eq : (if η = 1 then ∏ j ∈ s, a j * conj (a j) else 0) =
            if z = 1 then c else 0 := by
          by_cases e : z = 1
          · have same : η = θ := by
              funext j
              by_cases hj : j = i <;> simp [η,hj,e,one]
            rw [same,if_pos e]
          · have ne : η ≠ 1 := fun h => e (by simpa [η] using congrFun h i)
            rw [if_neg ne,if_neg e]
        have ph (t) : phase η t = phase θ t * (z : ℂ) ^ t i := by
          have id (j) : (η j : ℂ) ^ t j =
              (θ j : ℂ) ^ t j * (if j = i then (z : ℂ) ^ t j else 1) := by
            by_cases hj : j = i <;> simp [η,hj,one]
          simp only [phase,id,prod_mul_distrib,prod_ite_eq',mem_univ,if_true]
        rw [← eq]
        refine (ih η mem zero).congr fun n => ?_
        apply congrArg (expect _)
        funext t
        rw [ph]
        unfold w
        ring
      have lim := coordinate_limit hl ac he hi co (hf i) d hw test
      have ec : (if θ = 1 then ∏ j ∈ insert i s, a j * conj (a j) else 0) =
          c * a i * conj (a i) := by
        rw [prod_insert hi']
        unfold c
        split <;> ring
      rw [ec]
      refine lim.congr fun n => ?_
      apply congrArg (expect _)
      funext t
      rw [prod_insert hi']
      unfold w p
      ring
  have mem : (1 : ι → Circle) ∈ eigenProduct μ U := fun _ => Set.mem_insert _ _
  simpa only [phase_one,one_mul,if_true,prod_mul_distrib,← map_prod,a,p,point] using
    step univ 1 mem (fun _ _ => rfl)

end Dynamics.JointRotation.Cartesian
