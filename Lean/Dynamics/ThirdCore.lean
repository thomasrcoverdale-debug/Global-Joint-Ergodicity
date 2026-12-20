import Dynamics.ThirdSymm
import Dynamics.ThirdPower
import Dynamics.ThirdReduction
import Dynamics.NextEquivalence

/-! A single obstruction satisfying the reductions simultaneously.
The active list has least size among all failures, and its test depends
entirely on continuous spectrum. -/
open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join
open Diagonal
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1000000
variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ}

structure Obstruction.Reduced (o : Obstruction μ U ρ) : Prop where
  unit : o.R = 1
  smaller : ∀ t : Finset (Slots ι), t.card < o.s.card → Independent μ U ρ atTop t
  form : (∀ j ∈ o.s, ∃ i, j = Sum.inl i) ∨ (∀ j ∈ o.s, ∃ i, j = Sum.inr i) ∨
    (∀ i, Sum.inl i ∈ o.s ↔ Sum.inr i ∈ o.s)
  off : ∀ j ∈ o.s, ∀ i, OffKronecker μ (U i) (o.v j)
  strictly : ∀ j ∈ o.s, ¬ Approx μ (useMap U j) (o.v j)
  limits : ∀ (i : ι) (n : ℕ → ℤ) (c : Slots ι → ℂ),
    (∀ l ∈ o.s, Scales μ (U i) (o.v l) n (c l)) →
      (∀ j ∈ o.s, c j = 0) ∨ (∀ j ∈ o.s, ‖c j‖ = 1)

theorem reduced_failure (hl : ∀ n, Law (ρ n)) (he : ∀ i, Ergodic (U i) μ)
    (hi : ∀ i, Measurable ⇑(U i)⁻¹) (co : ∀ i j, Commute (U i) (U j))
    (pair : PairTests μ U ρ) (pure : PureTests μ U ρ)
    {f : ι → X → ℂ} (hf : ∀ i, BM (f i)) (bad : ¬ Doubled μ U ρ f) :
    ∃ o : Obstruction μ U ρ, o.Reduced := by
  have hu i := Pres.of_ergodic (he i) (hi i)
  obtain ⟨u,s,hs,small,shape⟩ := minimal_symmetric hl hu pair hf bad
  obtain ⟨v,hv,hb,off,hn⟩ := hs.off_witness hl he hi co pure
  have bv j : BM (v j) := ⟨hv j,1,zero_le_one,hb j⟩
  have hz (j) (hj : j ∈ s) : (∫ x, v j x ∂μ) = 0 := by
    cases j with
    | inl i => exact (off _ hj i).mean_zero (hu i)
    | inr i => exact (off _ hj i).mean_zero (hu i)
  have ha (j) (hj : j ∈ s) : ¬ Approx μ (useMap U j) (v j) := by
    obtain ⟨i,ei⟩ : ∃ i, useMap U j = U i := by cases j <;> exact ⟨_,rfl⟩
    rw [ei]
    intro a
    obtain ⟨k,hk⟩ := card_pos.mp (show 0 < (s.erase j).card by
      rw [card_erase_of_mem hj]
      have := hs.2.1
      omega)
    have d := ((off k (mem_erase.mp hk).2 i).spectrum (hu i) (bv k)).dispersed
    have z := hs.mixed_moment hl he hi co i hj hk hv hb d a
    rw [Function.update_eq_self] at z
    exact hn z
  letI : CompactSpace (Metric.closedBall (0:ℂ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hc := enc_meas hu bv hb
  obtain ⟨ν,hν,hg⟩ := graph_limit hl hu hc u
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < s.card by have := hs.2.1; omega)
  have both (cancel : Cancels ρ) := hard_sides hl cancel he hi co hs.1 bv hz hn
    (max 1 1) (le_max_right _ _) (fun l x => (hb l x).trans (le_max_left _ _))
  let o : Obstruction μ U ρ :=
    ⟨initial hl he hi co pair pure hf bad,u,s,v,j,1,hb,hu,hc,ν,hs,hj,bv,hz,ha j hj,hn,hν,hg,
     fun t h => hg.proper_law hc hs.1 (hs.2.2.1 t h),hg.distribution hl hu hc,
     fun h => (both h).1,fun h => (both h).2⟩
  refine ⟨o,rfl,small,shape,off,ha,?_⟩
  intro i n c lim
  exact scalar_dichotomy hs.2.1 (c := c) (fun _ h => hs.balance hl hu co hv hb hn
    (i := i) (n := n) (c := c) lim h)

/-- For all supporting individual laws, every smaller marginal is
relatively independent over the coded Kronecker factor. -/
theorem Obstruction.project_smaller (o : Obstruction μ U ρ)
    (hl : ∀ n, Law (ρ n))
    (co : ∀ i l, Commute (U i) (U l))
    {θ : ProbabilityMeasure (Slots ι → Model U o.R)}
    (occ : Occurs (fun n => twice (ρ n)) o.u o.graphs θ)
    (t : Finset (Slots ι)) (ht : t ⊂ o.s)
    (V : ι → Equiv.Perm (Model U o.R)) (i : ι)
    (hp : Pres (μ.map (encode U o.hb)) (V i))
    (eq : ∀ (n : ℤ) x, (V i ^ n) (encode U o.hb x) = encode U o.hb ((U i ^ n) x))
    {f : Tests ι (Model U o.R)} (hf : ∀ j, Measurable (f j)) (hb : ∀ j x, ‖f j x‖ ≤ 1) :
    (∫ y, ∏ j ∈ t, f j (y j) ∂θ.toMeasure) =
      ∫ y, ∏ j ∈ t, project (μ.map (encode U o.hb)) V (f j) (y j) ∂θ.toMeasure := by
  letI : CompactSpace (Metric.closedBall (0:ℂ) o.R) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  exact Occurs.proper_factor_project (hu := o.hu) (hc := o.hc) occ o.minimal ht hl co i
    (V := V) i hp eq hf hb

end Dynamics.JointRotation.Join
