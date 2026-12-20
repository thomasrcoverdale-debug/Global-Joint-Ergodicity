import Dynamics.JSpecEmbed

/-! A tilt by a common character preserves the zero-atom condition
when the character is trivial on the distinguished coordinate. -/

open Filter MeasureTheory Topology
open scoped BigOperators ComplexConjugate Classical
noncomputable section
namespace Dynamics.JointRotation

local instance tiltMeas : MeasurableSpace Circle := borel Circle
local instance tiltBorel : BorelSpace Circle := ⟨rfl⟩

variable {ι : Type}

def tiltedPair (i : ι) (θ : ι → Circle) (z : Bi) : Spectrum ι :=
  (θ, θ⁻¹) * freqPair (.inl i) (.inr i) z

theorem continuous_tiltedPair (i : ι) (θ : ι → Circle) : Continuous (tiltedPair i θ) :=
  continuous_const.mul (continuous_freqPair (.inl i) (.inr i))

theorem tiltedPair_zero (i : ι) (θ : ι → Circle) (ht : θ i = 1) {z : Bi}
    (h : tiltedPair i θ z = 1) : z = 1 := by
  apply Prod.ext
  · simpa [tiltedPair,freqPair,freqAxis,oneLine,ht] using
      congrArg (fun u : Spectrum ι => u.1 i) h
  · simpa [tiltedPair,freqPair,freqAxis,oneLine,ht] using
      congrArg (fun u : Spectrum ι => u.2 i) h

variable [Fintype ι]

theorem phase_inv_conj (θ : ι → Circle) (m : Times ι) :
    phase θ⁻¹ m = conj (phase θ m) := by
  simp only [phase,Pi.inv_apply,Circle.coe_inv_eq_conj,map_prod,map_zpow₀]

theorem paired_tilt (i : ι) (θ : ι → Circle) (z : Bi) (p : PairTimes ι) :
    paired (tiltedPair i θ z) p =
      (phase θ p.1 * conj (phase θ p.2)) * plane z (p.1 i, p.2 i) := by
  have e := paired_freqPair (.inl i) (.inr i) z p
  change paired (freqPair (.inl i) (.inr i) z) p = plane z (p.1 i,p.2 i) at e
  rw [← e]
  simp only [tiltedPair,paired,Prod.fst_mul,Prod.snd_mul,phase_mult,phase_inv_conj]
  exact mul_mul_mul_comm _ _ _ _

theorem tilt_slots {k : ZZ → ℂ} (hk : Represented k) (i : ι) (θ : ι → Circle)
    (ht : θ i = 1) :
    Spectral (fun p : PairTimes ι => (phase θ p.1 * conj (phase θ p.2)) * k (p.1 i, p.2 i)) := by
  induction hk with
  | basic μ h =>
    let f := tiltedPair i θ
    have hm : Measurable f := (continuous_tiltedPair i θ).measurable
    have hzero : μ.map f {1} = 0 := by
      rw [Measure.map_apply hm (measurableSet_singleton _)]
      exact measure_mono_null (fun _ hx => tiltedPair_zero i θ ht hx) h
    have he : (fun p : PairTimes ι => (phase θ p.1 * conj (phase θ p.2)) *
        ∫ z, plane z (p.1 i, p.2 i) ∂μ) = transform (μ.map f) := by
      funext p
      rw [transform,integral_map hm.aemeasurable (paired_cont p).aestronglyMeasurable]
      simp only [f,paired_tilt,integral_const_mul]
    rw [he]
    exact Spectral.basic _ hzero
  | add _ _ ih₁ ih₂ =>
    simp only [mul_add]
    exact Spectral.add ih₁ ih₂
  | scale c _ ih =>
    simp_rw [mul_left_comm _ c]
    exact Spectral.scale c ih

end Dynamics.JointRotation
