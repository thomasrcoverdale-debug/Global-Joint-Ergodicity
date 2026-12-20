import Dynamics.JSpecBase

/-! Pair spectral representations extend to the doubled time lattice
by setting all unused coordinates equal to the trivial character.
Distinct slots are essential for retaining zero mass at the identity. -/

open Filter MeasureTheory Topology
open scoped BigOperators ComplexConjugate Classical
noncomputable section
namespace Dynamics.JointRotation

local instance measJSpecEmbed : MeasurableSpace Circle := borel Circle
local instance borelJSpecEmbed : BorelSpace Circle := ⟨rfl⟩

variable {ι : Type}

def oneLine (i : ι) (z : Circle) : ι → Circle := fun j => if j = i then z else 1

def freqAxis : ι ⊕ ι → Circle → Spectrum ι
  | .inl i, z => (oneLine i z, 1)
  | .inr i, z => (1, oneLine i z)

def freqRead (θ : Spectrum ι) (i : ι ⊕ ι) : Circle := Sum.elim θ.1 θ.2 i

def freqPair (i j : ι ⊕ ι) (z : Bi) : Spectrum ι :=
  freqAxis i z.1 * freqAxis j z.2

theorem continuous_oneLine (i : ι) : Continuous (oneLine i) := by
  apply continuous_pi
  intro j
  by_cases h : j = i
  · simpa [oneLine,h] using (continuous_id : Continuous (fun z : Circle => z))
  · simpa [oneLine,h] using (continuous_const : Continuous (fun _ : Circle => (1 : Circle)))

theorem continuous_freqAxis (i : ι ⊕ ι) : Continuous (freqAxis i) := by
  cases i with
  | inl j => exact (continuous_oneLine j).prodMk continuous_const
  | inr j => exact continuous_const.prodMk (continuous_oneLine j)

theorem continuous_freqPair (i j : ι ⊕ ι) : Continuous (freqPair i j) :=
  ((continuous_freqAxis i).comp continuous_fst).mul
    ((continuous_freqAxis j).comp continuous_snd)

theorem read_freqAxis (i j : ι ⊕ ι) (z : Circle) :
    freqRead (freqAxis i z) j = if j = i then z else 1 := by
  cases i <;> cases j <;> simp [freqRead,freqAxis,oneLine]

theorem freqPair_zero (i j : ι ⊕ ι) (ne : i ≠ j) {z : Bi} (h : freqPair i j z = 1) :
    z = 1 := by
  have val (k : ι ⊕ ι) : freqRead (freqAxis i z.1) k * freqRead (freqAxis j z.2) k = 1 := by
    have t := congrArg (fun θ => freqRead θ k) h
    cases k <;> exact t
  apply Prod.ext
  · simpa only [read_freqAxis,if_pos rfl,if_neg ne,mul_one] using val i
  · simpa only [read_freqAxis,if_pos rfl,if_neg ne.symm,one_mul] using val j

variable [Fintype ι]

theorem phase_oneLine (i : ι) (z : Circle) (t : Times ι) :
    phase (oneLine i z) t = (z : ℂ) ^ t i := by
  unfold phase
  rw [Finset.prod_eq_single i]
  · simp [oneLine]
  · intro j _ hj
    simp [oneLine,hj]
  · simp

theorem paired_freqAxis (i : ι ⊕ ι) (z : Circle) (p : PairTimes ι) :
    paired (freqAxis i z) p = (z : ℂ) ^ slot p i := by
  cases i <;> simp [freqAxis,paired,slot,phase_oneLine,phase_one]

theorem phase_mult (θ ψ : ι → Circle) (u : Times ι) :
    phase (θ*ψ) u = phase θ u * phase ψ u := by
  simp only [phase,Pi.mul_apply,Circle.coe_mul,mul_zpow,Finset.prod_mul_distrib]

theorem paired_freqPair (i j : ι ⊕ ι) (z : Bi) (p : PairTimes ι) :
    paired (freqPair i j z) p = plane z (slot p i, slot p j) := by
  change paired (freqAxis i z.1 * freqAxis j z.2) p =
    (z.1:ℂ)^slot p i * (z.2:ℂ)^slot p j
  rw [← paired_freqAxis,← paired_freqAxis]
  simp only [paired,Prod.fst_mul,Prod.snd_mul,phase_mult]
  exact mul_mul_mul_comm _ _ _ _

theorem represented_slots {k : ZZ → ℂ} (hk : Represented k) (i j : ι ⊕ ι) (ne : i ≠ j) :
    Spectral (fun p : PairTimes ι => k (slot p i, slot p j)) := by
  induction hk with
  | basic μ h =>
    let f := freqPair i j
    have hm : Measurable f := (continuous_freqPair i j).measurable
    have hzero : μ.map f {1} = 0 := by
      rw [Measure.map_apply hm (measurableSet_singleton _)]
      exact measure_mono_null (fun _ hx => freqPair_zero i j ne hx) h
    have he : (fun p : PairTimes ι => ∫ z, plane z (slot p i, slot p j) ∂μ) =
        transform (μ.map f) := by
      funext p
      rw [transform,integral_map hm.aemeasurable (paired_cont p).aestronglyMeasurable]
      simp only [f,paired_freqPair]
    rw [he]
    exact Spectral.basic _ hzero
  | add _ _ ih₁ ih₂ => exact Spectral.add ih₁ ih₂
  | scale c _ ih => exact Spectral.scale c ih

end Dynamics.JointRotation
