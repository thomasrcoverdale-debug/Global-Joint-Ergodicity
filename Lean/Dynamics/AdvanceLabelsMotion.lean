import Dynamics.AdvanceLabelsState

/-! # Choosing one set of corrections on the original state space

Compare two translates of each representative group through a common
target on a positive set. The displacement between them lifts to every
typical actual state and all its time translates. The choices need not
be measurable in the displacement or compatible under addition.
-/
noncomputable section
open MeasureTheory Filter Topology
open scoped Classical
namespace Dynamics.Joint.Strip.Labels

/-- Transporting between actual and representative groups on the
two ends does not change the prescribed translation of names. -/
theorem Carries.through {A B C E Q H : Type} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [AddCommGroup E] [AddCommGroup Q] [AddAction Q H]
    {u : A → H} {v : B → H} {w : C → H} {t : E → H} {p : Q}
    (h : Carries u v (0:Q)) (k : Carries v w p) (m : Carries t w (0:Q)) :
    Carries u t p := by
  obtain ⟨e,he⟩ := h
  obtain ⟨f,hf⟩ := k
  obtain ⟨g,hg⟩ := m.back
  refine ⟨(e.trans f).trans g,fun a => ?_⟩
  change t (g (f (e a))) = _
  rw [hg,hf,he,neg_zero,zero_vadd,zero_vadd]

namespace Setting
variable {J U : Type} [Fintype J] (D : Setting J U)
    [MeasurableSpace U] (μ : Measure U)
    {K : Type} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
    [LocallyCompactSpace K] [MeasurableSpace K] [BorelSpace K]
    {ν : Measure K} [ν.IsAddHaarMeasure] [ν.InnerRegular]

/-- Only the coordinates, the radii of the strips and the correction
operators are changed. In particular this leaves Sample unchanged. -/
def adjust (C : Coordinates J) (r : J → ℝ) (hr : ∀ j, 0 < r j)
    (hs : ∀ j, r j < 1/4) (R : J → ℤ → D.Q) : Setting J U :=
  {D with C := C, r := r, hr := hr, hs := hs, R := R}

/-- The common target comparison is only needed on positive mass.
We choose the corrections before the strip coordinates. The same
corrections work in every slot. -/
theorem geometry_from_pairs
    (mp : ∀ j n, MeasurePreserving (D.T j n) μ μ)
    (add : ∀ j k n u, D.T j (k+n) u = D.T j n (D.T j k u))
    (coord : ∀ᵐ u ∂μ, ∃ h : D.H → ℝ, Continuous h ∧ (∀ a, 0 < h (D.name u a)) ∧
      Summable (fun a => (h (D.name u a)) ^ 2))
    (shift : ∀ j n, ∀ᵐ u ∂μ, Carries (D.name u) (D.name (D.T j n u)) (D.S j n))
    (z : U → K) (hz : MeasurePreserving z μ ν) (α : J → ℤ → K)
    (equiv : ∀ j n, ∀ᵐ u ∂μ, z (D.T j n u) = α j n + z u)
    (G : K → Type) [∀ k, AddCommGroup (G k)] (w : ∀ k, G k → D.H)
    (identify : ∀ᵐ u ∂μ, Carries (D.name u) (w (z u)) (0:D.Q))
    (A : ℕ → Set K) (meas : ∀ n, MeasurableSet (A n))
    (pos : 0 < ν (⋃ n, A n)) (P : ℕ → K → D.Q)
    (small : ∀ n, ∀ a ∈ A n, ∀ b ∈ A n, ∀ k,
      dist ((P n a - P n b) +ᵥ D.c k) (D.c k) < D.ε k / 20)
    (pairs : ∀ n, ∀ a ∈ A n, ∀ b ∈ A n, ∀ᵐ x ∂ν,
      ∃ (T : Type) (_ : AddCommGroup T) (v : T → D.H),
        Carries (w (a+x)) v (P n a) ∧ Carries (w (b+x)) v (P n b)) :
    ∃ V ∈ 𝓝 (0:K), ∃ R : K → D.Q, ∀ (C : Coordinates J) (r : J → ℝ)
      (hr : ∀ j, 0 < r j) (hs : ∀ j, r j < 1/4),
      (∀ j v, ‖stripMap (C.θ j) v‖ < r j → α j (C.q j * v.1) ∈ V) →
      (D.adjust C r hr hs (fun j n => R (α j n))).Geometry μ := by
  let W := {p : D.Q | ∀ k, dist (p +ᵥ D.c k) (D.c k) < D.ε k / 20}
  let V := {δ : K | ∃ p ∈ W, ∀ᵐ x ∂ν, Carries (w x) (w (δ+x)) p}
  have hV : V ∈ 𝓝 (0:K) := small_motion G w A meas pos W P small pairs
  have select (δ : K) : ∃ p : D.Q, δ ∈ V →
      p ∈ W ∧ ∀ᵐ x ∂ν, Carries (w x) (w (δ+x)) p := by
    by_cases h : δ ∈ V
    · obtain ⟨p,hp⟩ := h
      exact ⟨p,fun _ => hp⟩
    exact ⟨0,fun hd => (h hd).elim⟩
  choose R hR using select
  have transfer (j : J) (n : ℤ) : ∀ᵐ u ∂μ, α j n ∈ V →
      Carries (D.name u) (D.name (D.T j n u)) (R (α j n)) := by
    by_cases hv : α j n ∈ V
    · filter_upwards [identify,(mp j n).quasiMeasurePreserving.ae identify,
        equiv j n,hz.quasiMeasurePreserving.ae (hR _ hv).2] with u hu ht he hi _
      change Carries (D.name (D.T j n u)) (w (z (D.T j n u))) (0:D.Q) at ht
      rw [he] at ht
      exact hu.through hi ht
    exact ae_of_all _ fun _ h => (hv h).elim
  refine ⟨V,hV,R,fun C r hr hs inside => ⟨mp,add,?_⟩⟩
  have sh := ae_all_iff.mpr fun j => ae_all_iff.mpr (shift j)
  have tr := ae_all_iff.mpr fun j => ae_all_iff.mpr (transfer j)
  filter_upwards [coord,sh,tr] with u hc hu ht
  exact ⟨hc,hu,fun j v hv => ⟨ht j _ (inside j v hv),(hR _ (inside j v hv)).1⟩⟩

end Setting
end Dynamics.Joint.Strip.Labels
