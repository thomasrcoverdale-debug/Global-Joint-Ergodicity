import Dynamics.AdvanceExactGrouped
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

/-! # Faithfulness and the group law for the regular representation -/
open MeasureTheory Filter
noncomputable section
namespace Dynamics.JointRotation.Affine

set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 1800

variable {K : Type} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
  [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [μ.IsAddHaarMeasure]

def shift (a : K) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_add_left μ a)).toContinuousLinearMap

theorem shift_apply (a : K) (f : Lp ℂ 2 μ) :
    shift μ a f =ᵐ[μ] f ∘ (a + ·) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_add_left μ a)

theorem shift_add (a d : K) (f : Lp ℂ 2 μ) :
    shift μ (a+d) f = shift μ a (shift μ d f) := by
  apply Lp.ext
  refine (shift_apply μ _ _).trans (EventuallyEq.symm ?_)
  refine (shift_apply μ _ _).trans ?_
  refine ((measurePreserving_add_left μ a).quasiMeasurePreserving.ae_eq
    (shift_apply μ d f)).trans ?_
  exact ae_of_all _ fun x => by simp [Function.comp_apply,add_comm d a,← add_assoc]

def shiftIso (a : K) : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ :=
  LinearIsometryEquiv.ofSurjective
    (Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_add_left μ a)) (by
      intro f
      refine ⟨shift μ (-a) f,?_⟩
      change shift μ a (shift μ (-a) f) = f
      rw [← shift_add,add_neg_cancel]
      apply Lp.ext
      exact (shift_apply μ _ _).trans (ae_of_all _ fun x => by simp))

variable [CompactSpace K] [T2Space K] [IsProbabilityMeasure μ]

theorem shift_ne {x y : K} (ne : x ≠ y) : shift μ x ≠ shift μ y := by
  obtain ⟨f,fx,fy,_⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_singleton (X := K) (x := x)) (isClosed_singleton (x := y))
    (Set.disjoint_singleton.mpr ne)
  let g : C(K,ℂ) := ⟨fun a => (f a : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  let u := ContinuousMap.toLp 2 μ ℂ g
  have tr (a : K) : shift μ a u =ᵐ[μ] (fun z => g (a+z)) := by
    refine (shift_apply μ a u).trans ?_
    exact (measurePreserving_add_left μ a).quasiMeasurePreserving.ae_eq
        (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ g)
  intro eq
  have h := tr x
  rw [eq] at h
  have H := Measure.eq_of_ae_eq (h.symm.trans (tr y))
    (g.continuous.comp (continuous_const.add continuous_id))
    (g.continuous.comp (continuous_const.add continuous_id))
  have q : g (x+0) = g (y+0) := congrFun H 0
  rw [add_zero,add_zero] at q
  have hx : f x = 0 := fx (Set.mem_singleton _)
  have hy : f y = 1 := fy (Set.mem_singleton _)
  simp [g,hx,hy] at q

end Dynamics.JointRotation.Affine
