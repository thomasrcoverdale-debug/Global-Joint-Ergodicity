import Dynamics.FifthTensorDecay
import Dynamics.FifthMaximalSpectrum
import Dynamics.FifthDistal

/-! # Quasi-disjointness with a finite product on the other side
Use a single dispersed remainder on every rectangle of the product,
and relative orthogonality at each step of the marked tower. -/
noncomputable section
open MeasureTheory Filter Finset MeasurableSpace
open scoped Classical
namespace Dynamics.JointRotation.Join.Saturation.Inverse.Relative
variable {I Ω K : Type} [Fintype I] [mΩ : MeasurableSpace Ω] [mK : MeasurableSpace K]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {m : Measure K} [IsProbabilityMeasure m]
  {p : Ω → I → K} {q : Ω → K} {T : ℕ → Ω → Ω} {S : Equiv.Perm K}

def PureRectangles (μ : Measure Ω) (m : Measure K) (S : Equiv.Perm K)
    (q : Ω → K) (p : Ω → I → K) : Prop :=
  ∀ A : Set K, MeasurableSet A → ∀ B : I → Set K, (∀ i, MeasurableSet (B i)) →
    (∫ x in q ⁻¹' A, ∏ i, pureReal m S (B i) (p x i) ∂μ) =
      m.real A * ∏ i, m.real (B i)

def DisperseTests (m : Measure K) (S : Equiv.Perm K) : Prop :=
  ∀ A : Set K, MeasurableSet A → ∀ f : K → ℝ, Measurable f →
    (∀ x, ‖f x‖ ≤ 1) →
      Decays (fun n => ∫ x, (A.indicator (fun _ => (1:ℝ)) - pureReal m S A) (S^[n] x) * f x ∂m)

omit [IsProbabilityMeasure μ] in
private theorem box_value (hp : MeasurePreserving p μ (Measure.pi (fun _ => m)))
    (B : I → Set K) (hB : ∀ i, MeasurableSet (B i)) :
    μ.real (p ⁻¹' (Set.pi Set.univ B)) = ∏ i, m.real (B i) := by
  have mb : MeasurableSet (Set.pi Set.univ B) := MeasurableSet.univ_pi hB
  rw [Measure.real_def,← Measure.map_apply hp.measurable mb,hp.map_eq,Measure.pi_pi,
    ENNReal.toReal_prod]
  rfl

private theorem pure_regression (hp : MeasurePreserving p μ (Measure.pi (fun _ => m)))
    (hq : MeasurePreserving q μ m) (pure : PureRectangles μ m S q p)
    (B : I → Set K) (hB : ∀ i, MeasurableSet (B i)) :
    μ[tensorR (fun i => pureReal m S (B i)) ∘ p|mK.comap q] =ᵐ[μ]
      fun _ => μ.real (p ⁻¹' (Set.pi Set.univ B)) := by
  let u := tensorR (fun i => pureReal m S (B i)) ∘ p
  have iu : Integrable u μ := (integrable_const _).mono'
    ((tensorR.meas fun _ => pureReal_meas _ _ _).comp hp.measurable).aestronglyMeasurable
      (ae_of_all _ fun _ => tensorR.bd (fun _ => pureReal_bound _ _ _) _)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hq.measurable.comap_le iu
    (fun _ _ _ => integrable_const _) ?_ stronglyMeasurable_const.aestronglyMeasurable).symm
  rintro _ ⟨A,hA,rfl⟩ _
  rw [setIntegral_const, smul_eq_mul,box_value hp B hB]
  have eq : μ.real (q ⁻¹' A) = m.real A := by
    rw [Measure.real_def,← Measure.map_apply hq.measurable hA,hq.map_eq]; rfl
  rw [eq]
  exact (pure A hA B hB).symm

set_option maxHeartbeats 800000 in
theorem product_split (hp : MeasurePreserving p μ (Measure.pi (fun _ => m)))
    (hq : MeasurePreserving q μ m) (hs : Pres m S)
    (eq : ∀ n x i, p (T n x) i = S^[n] (p x i))
    (pure : PureRectangles μ m S q p) (mix : DisperseTests m S)
    (B : I → Set K) (hB : ∀ i, MeasurableSet (B i)) :
    GeneratorSplit μ T ((MeasurableSpace.pi).comap p) (mK.comap q)
      (p ⁻¹' Set.pi Set.univ B) := by
  let f := fun i => (B i).indicator (fun _ => (1:ℝ))
  let g := fun i => pureReal m S (B i)
  let u : Ω → ℝ := tensorR f ∘ p
  let v : Ω → ℝ := tensorR g ∘ p
  have mf (i) : Measurable (f i) := measurable_const.indicator (hB i)
  have mg (i) : Measurable (g i) := pureReal_meas _ _ _
  have bf (i x) : ‖f i x‖ ≤ 1 := by by_cases hx : x ∈ B i <;> simp [f,hx]
  have bg (i x) : ‖g i x‖ ≤ 1 := pureReal_bound _ _ _ _
  have mu : Measurable[MeasurableSpace.pi.comap p] u :=
    (tensorR.meas mf).comp (Measurable.of_comap_le le_rfl)
  have mv : Measurable[MeasurableSpace.pi.comap p] v :=
    (tensorR.meas mg).comp (Measurable.of_comap_le le_rfl)
  refine ⟨1,fun _ => u - v,fun _ => (mu.sub mv).stronglyMeasurable,
    fun _ => ⟨1+1,ae_of_all _ fun x => (norm_sub_le _ _).trans
      (add_le_add (tensorR.bd bf _) (tensorR.bd bg _))⟩,?_,?_⟩
  · intro _ k
    have ms (n : ℕ) := (natural_pres hs n).measurable
    have aux (w : I → K → ℝ) (mw : ∀ i, Measurable (w i)) (bw : ∀ i x, ‖w i x‖ ≤ 1) :
        Decays (fun n => (∫ x, u (T n x) * tensorR w (p (T k x)) ∂μ) -
          ∫ x, v (T n x) * tensorR w (p (T k x)) ∂μ) := by
      let h := fun i => w i ∘ S^[k]
      have mh (i) : Measurable (h i) := (mw i).comp (ms k)
      have bh (i x) : ‖h i x‖ ≤ 1 := bw i _
      have e (x) : tensorR w (p (T k x)) = tensorR h (p x) := by simp [tensorR,eq,h]
      simp_rw [e]
      exact tensorR.mixed hp ms eq mf bf mg bg mh bh
        (fun i => mix (B i) (hB i) (h i) (mh i) (bh i))
    have a := aux f mf bf
    have b := aux g mg bg
    have i (w : I → K → ℝ) (mw : ∀ j, Measurable (w j)) (bw : ∀ j x, ‖w j x‖ ≤ 1)
        (n) : MemLp (fun x => tensorR w (p (T n x))) 2 μ := by
      have mpt : Measurable (fun x => p (T n x)) := measurable_pi_lambda _ fun j => by
        simp_rw [eq]
        exact (ms n).comp ((measurable_pi_apply j).comp hp.measurable)
      exact MemLp.of_bound ((tensorR.meas mw).comp mpt).aestronglyMeasurable 1
        (ae_of_all _ fun _ => tensorR.bd bw _)
    have iu (n) : MemLp (u ∘ T n) 2 μ := i f mf bf n
    have iv (n) : MemLp (v ∘ T n) 2 μ := i g mg bg n
    have e (n) : (∫ x, (u - v) (T n x) * (u - v) (T k x) ∂μ) =
        ((∫ x, u (T n x) * u (T k x) ∂μ) - ∫ x, v (T n x) * u (T k x) ∂μ) -
        ((∫ x, u (T n x) * v (T k x) ∂μ) - ∫ x, v (T n x) * v (T k x) ∂μ) := by
      simp only [Pi.sub_apply,mul_sub,sub_mul]
      simp only [← Function.comp_apply (f := u) (g := T n),
        ← Function.comp_apply (f := v) (g := T n),
        ← Function.comp_apply (f := u) (g := T k),
        ← Function.comp_apply (f := v) (g := T k)]
      refine (integral_sub (((iu n).integrable_mul (iu k)).sub ((iv n).integrable_mul (iu k)))
        (((iu n).integrable_mul (iv k)).sub ((iv n).integrable_mul (iv k)))).trans ?_
      exact congrArg₂ (· - ·) (integral_sub ((iu n).integrable_mul (iu k)) ((iv n).integrable_mul (iu k)))
        (integral_sub ((iu n).integrable_mul (iv k)) ((iv n).integrable_mul (iv k)))
    refine (a.add (b.mul (-1))).mono fun n => ?_
    rw [e,Real.norm_eq_abs,abs_abs,neg_one_mul,← sub_eq_add_neg]
    exact le_rfl
  · have e : (p ⁻¹' Set.pi Set.univ B).indicator (fun _ => (1:ℝ)) = u := by
      change _ = tensorR (fun i => (B i).indicator (fun _ => (1:ℝ))) ∘ p
      rw [← tensorR.box]
      rfl
    rw [e,Fin.sum_univ_one,sub_sub_cancel]
    exact pure_regression hp hq pure B hB

end Dynamics.JointRotation.Join.Saturation.Inverse.Relative

