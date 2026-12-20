import Dynamics.AdvanceLabelsSections
import Dynamics.AdvanceLabelsReturns
import Dynamics.JJoinSquare

/-! # The marked orbit from relative-square decay and fibre transport

The scalar observable on the parameter space can be the marked
coefficient masked by the selected piece. The line functions below
use the conjugate representatives. Transport may change any of them
by an arbitrary phase. We obtain the precise infinite image required
in `RotationData.mk`, on almost every active state.
-/
noncomputable section
open MeasureTheory Filter Topology TopologicalSpace
open scoped Classical
namespace Dynamics.Joint.Strip.Labels

variable {Y : Type} [MeasurableSpace Y]

/-- Pulling back along a measure space isomorphism leaves an absolute
coefficient unchanged when the representative changes by a phase. -/
theorem coefficient_back {ν ν' : Measure Y} (e : Y ≃ᵐ Y)
    (he : MeasurePreserving e ν ν') (F g F' g' : Y → ℂ)
    (shift : ∀ y, F' (e y) = F y)
    (phase : ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ y, g' (e y) = c * g y) :
    ‖∫ y, F' y * g' y ∂ν'‖ = ‖∫ y, F y * g y ∂ν‖ := by
  obtain ⟨c,hc,h⟩ := phase
  rw [← he.integral_comp' (fun y => F' y * g' y)]
  have eq : (fun y => F' (e y) * g' (e y)) = fun y => c * (F y * g y) := by
    funext y
    rw [shift,h,mul_left_comm]
  rw [eq, integral_const_mul,norm_mul,hc,one_mul]

variable {U K H Q : Type} [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ]
    [TopologicalSpace K] [SecondCountableTopology K] [MeasurableSpace K] [OpensMeasurableSpace K]
    [MetricSpace H] [AddCommGroup Q] [AddAction Q H] [IsIsometricVAdd Q H]

/-- Abundance of the marked names on the full strip. The coordinate
patch is allowed to depend on the point. The radius and the choice
of small displacements can be made after fixing the active point. -/
theorem marked_strip
    (T : ℕ → U → U) (mp : ∀ n, MeasurePreserving (T n) μ μ)
    (add : ∀ k n u, T (k+n) u = T n (T k u))
    (z : U → K) (mz : Measurable z)
    (f : U → ℝ) (mf : Measurable f) (nf : ∀ u, 0 ≤ f u) (M : ℝ) (bf : ∀ u, f u ≤ M)
    {I : U → Type} [∀ u, AddCommGroup (I u)]
    (name : ∀ u, I u → H) (mark : ∀ u, I u)
    (fin : ∀ᵐ u ∂μ, ∀ h, {i | name u i = h}.Finite)
    (b : U → H) (c : H) (ε : ℝ)
    (sectionOn : ∀ᵐ u ∂μ, 0 < f u → b u = name u (mark u) ∧
      SectionAt (name u) (b u) c ε)
    (ν : U → Measure Y) [∀ u, IsProbabilityMeasure (ν u)]
    (F : U → ℕ → Y → ℂ) (g : ∀ u, I u → Y → ℂ)
    (hM : 0 ≤ M) (mF : ∀ u n, Measurable (F u n)) (bF : ∀ u n y, ‖F u n y‖ ≤ M)
    (mg : ∀ u i, Measurable (g u i)) (bg : ∀ u i y, ‖g u i y‖ ≤ 1)
    (sq : ∀ᵐ u ∂μ, ∀ᵐ p ∂(ν u).prod (ν u), Tendsto (fun n => square (F u) n p) atTop (𝓝 0))
    (at_zero : ∀ᵐ u ∂μ, f u ≤ ‖∫ y, F u 0 y * g u (mark u) y ∂ν u‖)
    (S : ℤ →+ Q)
    (move : ∀ᵐ u ∂μ, ∀ n : ℕ, ∃ (a : I u ≃+ I (T n u)) (e : Y ≃ᵐ Y),
      MeasurePreserving e (ν u) (ν (T n u)) ∧
      (∀ y, F (T n u) 0 (e y) = F u n y) ∧
      ∀ i, name (T n u) (a i) = S n +ᵥ name u i ∧
        ∃ d : ℂ, ‖d‖ = 1 ∧ ∀ y, g (T n u) (a i) (e y) = d * g u i y) :
    ∀ᵐ u ∂μ, 0 < f u →
      ∀ (D : Type) (_ : Fintype D) (θ : D → ℝ) (r : ℝ) (q : ℤ), 0 < q →
      ∀ (R : ℤ → Q) (V : Set K), V ∈ 𝓝 (z u) →
      (∀ n : ℕ, q.toNat ∣ n → z (T n u) ∈ V → 0 < f (T n u) →
        (∃ m : ℤ, ∃ a, (n:ℤ) = q*m ∧ ‖stripMap θ (m,a)‖ < r) ∧
        R n +ᵥ b u ∈ Set.range (name (T n u)) ∧ dist (R n +ᵥ c) c < ε/20) →
      ((fun m : ℤ => (R (q*m) - S (q*m)) +ᵥ b u) ''
        {m | ∃ a, ‖stripMap θ (m,a)‖ < r}).Infinite := by
  let coeff := fun u (i : I u) (n : ℕ) => ‖∫ y, F u n y * g u i y ∂ν u‖
  have decay : ∀ᵐ u ∂μ, ∀ i, (∀ n, 0 ≤ coeff u i n) ∧
      Tendsto (Cesaro (coeff u i)) atTop (𝓝 0) := by
    filter_upwards [sq] with u hu i
    exact ⟨fun _ => norm_nonneg _,coefficient_decay (μ := ν u) hM
      (mF u) (bF u) hu (g u i) (mg u i) (bg u i)⟩
  have all := infinite_return_names T mp add z mz f mf nf M bf name fin coeff decay
  have good := ae_all_iff.mpr (fun n => (mp n).quasiMeasurePreserving.ae (sectionOn.and at_zero))
  filter_upwards [all,good,move,sectionOn] with u inf hu ht hb pos D fd θ r q hq R V hV ret
  refine inf pos q.toNat (by omega) V hV _ ?_
  intro n hd hn hp
  obtain ⟨⟨m,a,eq,valid⟩,inside,small⟩ := ret n hd hn hp
  obtain ⟨hm,hs⟩ := (hu n).1 hp
  have hov := overlap (R n) ((hb pos).2.near) hs.near small inside hs.sep
  obtain ⟨A,e,he,hF,hg⟩ := ht n
  let i := A.symm (mark (T n u))
  obtain ⟨hi,hphase⟩ := hg i
  rw [show A i = mark (T n u) from A.apply_symm_apply _] at hi hphase
  refine ⟨i,?_,(hu n).2.trans_eq (coefficient_back e he _ _ _ _ hF hphase)⟩
  refine ⟨m,⟨a,valid⟩,?_⟩
  change (R (q*m) - S (q*m)) +ᵥ b u = name u i
  rw [← eq,sub_eq_add_neg,add_comm,add_vadd,hov,hm,hi,← add_vadd,neg_add_cancel,zero_vadd]

end Dynamics.Joint.Strip.Labels
