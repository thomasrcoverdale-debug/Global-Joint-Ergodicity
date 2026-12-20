import Dynamics.SixthLatticeSelection

/-! # A single rounded relation from a positive target coupling
Only the target coupling has an absolute continuity hypothesis.
The layout distribution is any sequence of discrete probability laws. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Classical
namespace Dynamics.JointRotation.Join
open Dynamics.Joint.Strip
open Dynamics.Joint.Strip.Labels

variable {X : Type} [Countable X] {J U : Type} [Fintype J] [MeasurableSpace U] (D : Setting J U)
    [SecondCountableTopology D.H] {μ : Measure U} [IsProbabilityMeasure μ]
    {Ω V : Type} [MeasurableSpace Ω] [MeasurableSpace V] [StandardBorelSpace Ω]
    [StandardBorelSpace U] [StandardBorelSpace V]
    {ρ : Measure Ω} [IsProbabilityMeasure ρ] {ν : Measure V}
    {Γ : Type} [AddCommGroup Γ] [Countable Γ] [MeasurableSpace Γ] [AddAction Γ U]
    [MeasurableVAdd Γ U] [ErgodicVAdd Γ U μ]


set_option maxHeartbeats 800000 in
theorem fixed_of_coupling (time : X → J → ℤ) (q : ℕ → X → ℝ)
    (law : ∀ n, prob (q n)) (H : X → ℂ)
    (pos : Positive (fun n => mean (q n) (fun x => ‖H x‖)))
    (E : X → Set U) (mE : ∀ t, MeasurableSet (E t))
    (C : ℝ) (hC : 0 < C) (bound : ∀ t, ‖H t‖ ≤ C * μ.real (E t))
    (B : Γ → D.Q)
    (acts : ∀ g, ∀ᵐ u ∂μ, Carries (D.name u) (D.name (g +ᵥ u)) (B g))
    (T : J → Equiv.Perm U) (pres : ∀ j, JointRotation.Pres μ (T j))
    (ident : ∀ j n, D.T j n = ⇑((T j)^n))
    (commute : ∀ j t (g : Γ) u, D.T j t (g +ᵥ u) = g +ᵥ D.T j t u)
    (coord : ∀ᵐ u ∂μ, ∃ h : D.H → ℝ, Continuous h ∧ (∀ a, 0 < h (D.name u a)) ∧
      Summable (fun a => (h (D.name u a)) ^ 2))
    (shift : ∀ᵐ u ∂μ, ∀ j n, Carries (D.name u) (D.name (D.T j n u)) (D.S j n))
    (x : Ω → U) (y : Ω → V) (mx : Measurable x) (my : Measurable y)
    (ac : ρ.map (fun ω => (y ω,x ω)) ≪ ν.prod μ)
    {L : V → Type} [∀ v, AddCommGroup (L v)] (w : ∀ v, L v → D.H) (p : Ω → D.Q)
    (mp : ∀ (c : D.H) (q : D.Q), Measurable (fun ω => dist (p ω +ᵥ c) (q +ᵥ c)))
    {A : Set Ω} (mA : MeasurableSet A) (pA : 0 < ρ A)
    (carr : ∀ᵐ ω ∂ρ, ω ∈ A → Carries (D.name (x ω)) (w (y ω)) (p ω))

    (a : ∀ u, ℕ → D.I u) (sur : ∀ u, Function.Surjective (a u))
    (near : ∀ j c, Measurable (fun u => dist (D.b j u) c))
    (meas : ∀ j n, Measurable (fun u => dist (D.name u (a u n)) (D.b j u)))
    {Y : Type} [MeasurableSpace Y]
    (mf : Measurable D.f) (nf : ∀ u, 0 ≤ D.f u) (M : ℝ) (bf : ∀ u, D.f u ≤ M)
    (mark : ∀ u, D.I u)
    (marked : ∀ᵐ u ∂μ, 0 < D.f u → D.b D.i u = D.name u (mark u))
    (η : U → Measure Y) [∀ u, IsProbabilityMeasure (η u)]
    (F : U → ℕ → Y → ℂ) (g : ∀ u, D.I u → Y → ℂ)
    (hM : 0 ≤ M) (mF : ∀ u n, Measurable (F u n)) (bF : ∀ u n y, ‖F u n y‖ ≤ M)
    (mg : ∀ u i, Measurable (g u i)) (bg : ∀ u i y, ‖g u i y‖ ≤ 1)
    (sq : ∀ᵐ u ∂μ, ∀ᵐ z ∂(η u).prod (η u), Tendsto (fun n => square (F u) n z) atTop (𝓝 0))
    (coeff : ∀ᵐ u ∂μ, D.f u ≤ ‖∫ y, F u 0 y * g u (mark u) y ∂η u‖)
    (move : ∀ᵐ u ∂μ, ∀ n : ℕ, ∃ (l : D.I u ≃+ D.I (D.T D.i n u)) (d : Y ≃ᵐ Y),
      MeasurePreserving d (η u) (η (D.T D.i n u)) ∧
      (∀ y, F (D.T D.i n u) 0 (d y) = F u n y) ∧
      ∀ i, D.name (D.T D.i n u) (l i) = D.S D.i n +ᵥ D.name u i ∧
        ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ y, g (D.T D.i n u) (l i) (d y) = z * g u i y)
    (event : ∀ t, ∀ᵐ u ∂μ, u ∈ E t →
      0 < D.f (D.T D.i (time t D.i) u) ∧
      ∃ b : D.I u, ∃ l : J → D.I u, D.name u b = D.anchor u ∧
        (∀ j, D.S j (time t j) +ᵥ D.name u (l j) =
          D.b j (D.T j (time t j) u)) ∧ b + ∑ j, l j = 0) :
    FixedRelation time q := by
  obtain ⟨c,r,P,hr,mP,patch,cover⟩ := D.patches a sur near meas coord
  let W : (J → ℕ) → Setting J U := fun k =>
    { D with
      c := fun j => c (k j)
      ε := fun j => r (k j)
      ep := fun j => hr (k j)
      f := (P D.i (k D.i)).indicator D.f }
  choose B' s hs ss geo using fun k => (W k).geometry_of_coupling B acts T pres ident commute
    coord shift x y mx my ac w p (fun j => mp (c (k j))) mA pA carr
  let D' := fun k => (W k).adjust (B' k) (s k) (hs k) (ss k) D.R
  let τ := fun t j => D.T j (time t j)
  have mτ (t j) : MeasurePreserving (τ t j) μ μ := by
    unfold τ
    rw [ident]
    exact pres j _
  refine positive_pieces law H pos E P τ D' C hC bound mE mP mτ ?_ geo ?_ ?_
  · intro t
    filter_upwards [event t,shift,ae_all_iff.mpr fun j =>
      (mτ t j).quasiMeasurePreserving.ae cover] with u he sh cov hu j
    obtain ⟨_,b,l,_,hl,_⟩ := he hu
    apply cov j j
    rw [← hl]
    exact (sh j _).maps ⟨l j,rfl⟩
  · intro k
    let Q := P D.i (k D.i)
    have low (u) : 0 ≤ Q.indicator D.f u := Set.indicator_nonneg (fun v _ => nf v) u
    have high (u) : Q.indicator D.f u ≤ D.f u := by
      by_cases h : u ∈ Q
      · rw [Set.indicator_of_mem h]
      · rw [Set.indicator_of_not_mem h]
        exact nf u
    refine .mk (mf.indicator (mP _ _)) low M (fun u => (high u).trans (bf u)) mark ?_
      η F g hM mF bF mg bg sq (coeff.mono (fun u hu => (high u).trans hu)) move
    filter_upwards [marked] with u hu pos
    change 0 < Q.indicator D.f u at pos
    refine ⟨hu (pos.trans_le (high u)),patch _ _ u ?_⟩
    by_contra hn
    change u ∉ Q at hn
    rw [Set.indicator_of_not_mem hn] at pos
    exact lt_irrefl _ pos
  · intro k t
    filter_upwards [event t] with u he hu hp
    refine ⟨fun j => patch _ _ _ (hp j),?_,(he hu).2⟩
    change 0 < (P D.i (k D.i)).indicator D.f (τ t D.i u)
    have hh : τ t D.i u ∈ P D.i (k D.i) := hp D.i
    rw [Set.indicator_of_mem hh]
    exact (he hu).1

end Dynamics.JointRotation.Join
