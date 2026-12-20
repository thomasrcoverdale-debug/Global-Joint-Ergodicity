import Dynamics.JoinProduct
import Dynamics.JoinKron
import Dynamics.JoinPlanes

/-! A narrower inverse problem for Theorem D.
The antecedent below is constructed from the actual systems and laws.
The remaining task starts with a minimal nonproduct joining and asks
for compatible transport data of positive averaged mass. -/

open Filter MeasureTheory Topology Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join

variable {ι X : Type} [Fintype ι] [MeasurableSpace X] (μ : Measure X)
    (U : ι → Equiv.Perm X) (ρ : ℕ → Times ι → ℝ)

/-- The output of the initial joining construction. The plane statement
is for the innermost layout at fixed earlier law, before taking the
remaining limits. The earlier law may have infinite support. -/
def Initial : Prop :=
  ∃ (u : Ultrafilter ℕ) (s : Finset (Slots ι)) (v : Tests ι X)
      (R : ℝ) (hb : ∀ j x, ‖v j x‖ ≤ R) (ν : Measure (Slots ι → Model U R)),
    Minimal μ U ρ u s ∧ (∀ j, BM (v j)) ∧ (∀ j ∈ s, (∫ x, v j x ∂μ) = 0) ∧
    IsProbabilityMeasure ν ∧ GraphLimit μ U ρ u (encode U hb) ν ∧
    (∀ j, ν.map (fun y => y j) = μ.map (encode U hb)) ∧
    (∀ i m, MeasurePreserving (fun y : Slots ι → Model U R =>
      fun j => shift (generator U i ^ (m : ℤ)) (y j)) ν ν) ∧
    (∀ t, t ⊂ s → ν.map (fun y (j : t) => y j.val) = Measure.pi (fun _ : t => μ.map (encode U hb))) ∧
    (∫ y, ∏ j ∈ s, sensor j (y j) ∂ν) ≠ 0 ∧
    (∀ t, ∀ w : Tests ι X, (∀ j, Approx μ (useMap U j) (w j)) →
      Tendsto (sample μ U ρ t w) atTop (𝓝 (product μ t w))) ∧
    (∀ t, t ⊂ s → ∀ {d : ℕ} {q : (Fin d → PairTimes ι) → ℝ}, prob q →
      ∀ (φ : (Fin d → PairTimes ι) → ℂ) {D : ℝ}, (∀ a, ‖φ a‖ ≤ D) →
      ∀ F : Slots ι → ((Fin d → Slots ι) → X) → ℂ, (∀ j, BM (F j)) →
        Tendsto (fun n => expect q (fun a => φ a * expect (twice (ρ n)) (fun p =>
          ∫ x, ∏ j ∈ t, F j (face U a (graph U p x j)) ∂μ)))
          atTop (𝓝 (expect q (fun a => φ a * ∏ j ∈ t, ∫ x, F j (face U a x) ∂μ))))

def Inverse : Prop :=
  ∀ r : ℕ → Times ι → ℝ, (∀ n, Law (r n)) → Initial μ U r → LocalWitness r

variable {μ U ρ} [IsProbabilityMeasure μ]

theorem initial (hl : ∀ n, Law (ρ n)) (he : ∀ i, Ergodic (U i) μ)
    (hi : ∀ i, Measurable ⇑(U i)⁻¹) (co : ∀ i j, Commute (U i) (U j))
    (hp : PairTests μ U ρ) (pure : PureTests μ U ρ)
    {f : ι → X → ℂ} (hf : ∀ i, BM (f i)) (bad : ¬ Doubled μ U ρ f) :
    Initial μ U ρ := by
  have hu i := Pres.of_ergodic (he i) (hi i)
  obtain ⟨u,s,v,R,hb,ν,hs,hv,hz,hν,hg,marg,inv,_,ne⟩ :=
    minimal_law hl hu co hp hf bad
  letI : CompactSpace (Metric.closedBall (0:ℂ) R) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  refine ⟨u,s,v,R,hb,ν,hs,hv,hz,hν,hg,marg,inv,?_,ne,?_,?_⟩
  · intro t ht
    exact hg.proper_law (enc_meas hu hv hb) hs.1 (hs.2.2.1 t ht)
  · exact fun t _ h => pure_marginal hl he hi pure t h
  · intro t ht d q hq φ D hφ F hF
    exact hs.array hl hu ht hq φ hφ F hF

theorem reconstruct (he : ∀ i, Ergodic (U i) μ)
    (hi : ∀ i, Measurable ⇑(U i)⁻¹) (co : ∀ i j, Commute (U i) (U j))
    (h : Inverse μ U) : Reconstruct μ U := by
  intro r hl hp pure f hm hb bad
  exact h r hl (initial hl he hi co hp pure
    (f := f) (fun i => ⟨hm i,1,zero_le_one,hb i⟩) bad)

end Dynamics.JointRotation.Join
