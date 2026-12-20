import Dynamics.FourthBase

/-! # Local representatives on the original compact model

Each coordinate of a rotation tuple recovers the full tuple almost surely.
Pulling the jointly measurable list back along this inverse allows the
line projections to use a single state variable.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped Classical InnerProductSpace
noncomputable section
namespace Dynamics.JointRotation.Join

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 700000

variable {I J K : Type} [Fintype I] [MeasurableSpace K]
  {k : ProbabilityMeasure (I → K)} {m : Measure K} {d : K → ℕ → Bool}
  {f : I → K → ℂ} {κ : Kernel (ℕ → Bool) K} {ξ : Kernel (I → ℕ → Bool) (I → K)}

/-- Either direction of the coordinate identification preserves the law.
This permits the transfer of almost sure conditions without a separate
measurability check on their predicates. -/
theorem RotationData.local_inverse (R : RotationData k m d f κ ξ) (i : I) :
    ∃ p : (ℕ → Bool) → I → ℕ → Bool,
      MeasurePreserving p (m.map d) (k.toMeasure.map (rotationTuple d)) ∧
      (∀ᵐ q ∂k.toMeasure.map (rotationTuple d), p (q i) = q) ∧
      ∀ᵐ t ∂m.map d, p t i = t := by
  obtain ⟨p,mp,hp⟩ := R.links i
  have back : ∀ᵐ q ∂k.toMeasure.map (rotationTuple d), p (q i) = q := by
    apply (ae_map_iff (rotationTuple.meas R.measurable).aemeasurable
      ((mp.comp (measurable_pi_apply i)).stronglyMeasurable.measurableSet_eq_fun
        measurable_id.stronglyMeasurable)).mpr
    exact hp.mono fun _ h => h.symm
  refine ⟨p,⟨mp,?_⟩,back,?_⟩
  · rw [← (R.marginal i).map_eq,Measure.map_map mp (measurable_pi_apply i)]
    exact (Measure.map_congr back).trans Measure.map_id
  · rw [← (R.marginal i).map_eq]
    apply (ae_map_iff (measurable_pi_apply i).aemeasurable
      (((measurable_pi_apply i).comp mp).stronglyMeasurable.measurableSet_eq_fun
        measurable_id.stronglyMeasurable)).mpr
    exact back.mono fun _ h => congrFun h i

/-- A single family on K realizes all the listed lines. Orthogonality and
normalization are tested on the local cell laws. Constant identity entries
remain identically one, including on exceptional cells. -/
theorem RotationData.local_lines [IsMarkovKernel κ] (R : RotationData k m d f κ ξ)
    (G : J → (I → ℕ → Bool) → I → K → ℂ)
    (mg : ∀ n i, Measurable (fun z : (I → ℕ → Bool) × K => G n z.1 i z.2))
    (bg : ∀ n q i x, ‖G n q i x‖ ≤ 1)
    (orth : ∀ᵐ q ∂k.toMeasure.map (rotationTuple d),
      (∀ n i, (∀ x, G n q i x = 0) ∨ (∀ x, ‖G n q i x‖ = 1)) ∧
      (∀ n l, n ≠ l → ∀ i, (∫ x, ⟪G n q i x,G l q i x⟫_ℂ ∂κ (q i)) = 0)) :
    ∃ χ : I → J → K → ℂ, (∀ i j, BM (χ i j)) ∧
      (∀ i j l, j ≠ l → ∀ᵐ t ∂m.map d, (∫ x, ⟪χ i j x,χ i l x⟫_ℂ ∂κ t) = 0) ∧
      (∀ i j, ∀ᵐ t ∂m.map d, (∀ᵐ x ∂κ t, χ i j x = 0) ∨
        (∫ x, ⟪χ i j x,χ i j x⟫_ℂ ∂κ t) = 1) ∧
      (∀ᵐ q ∂k.toMeasure.map (rotationTuple d), ∀ n i, χ i n =ᵐ[κ (q i)] G n q i) ∧
      ∀ j, (∀ q i x, G j q i x = 1) → ∀ i, χ i j = fun _ => 1 := by
  choose p pres back forth using R.local_inverse
  let χ := fun i n x => G n (p i (d x)) i x
  have agree (i) : ∀ᵐ t ∂m.map d, ∀ n, χ i n =ᵐ[κ t] G n (p i t) i := by
    filter_upwards [R.read] with t ht n
    filter_upwards [ht] with x hx
    simp only [χ,hx]
  refine ⟨χ,fun i n => ⟨(mg n i).comp
    (((pres i).measurable.comp R.measurable).prodMk measurable_id),
    1,zero_le_one,fun _ => bg _ _ _ _⟩,?_,?_,?_,?_⟩
  · intro i j l h
    filter_upwards [agree i,forth i,(pres i).quasiMeasurePreserving.ae orth] with t he ht ho
    have e := ho.2 j l h i
    rw [ht] at e
    refine Eq.trans (integral_congr_ae ?_) e
    filter_upwards [he j,he l] with x hj hl
    rw [hj,hl]
  · intro i j
    filter_upwards [agree i,(pres i).quasiMeasurePreserving.ae orth] with t he ho
    rcases ho.1 j i with hz|hu
    · exact Or.inl ((he j).mono fun x hx => hx.trans (hz x))
    right
    refine Eq.trans (b := ∫ _ : K, (1 : ℂ) ∂κ t) (integral_congr_ae ?_) (by simp)
    filter_upwards [he j] with x hx
    rw [hx,inner_self_eq_norm_sq_to_K,hu]
    simp
  · have transfer (i) := (R.marginal i).quasiMeasurePreserving.ae (agree i)
    filter_upwards [ae_all_iff.mpr transfer,ae_all_iff.mpr back] with q hq hb n i
    simpa only [hb i] using hq i n
  · intro j hj i
    exact funext fun x => hj _ i x

end Dynamics.JointRotation.Join
