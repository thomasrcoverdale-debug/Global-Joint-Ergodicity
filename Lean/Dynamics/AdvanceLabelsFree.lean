import Dynamics.AdvanceLabelsPacking
import Dynamics.AdvanceLabelsMotion

/-! # Marked infinitude without any auxiliary rotation coordinate

In this version, corrections may be chosen after fixing the state.
We do not assume such a choice depends measurably on the state. The
relative-square hypothesis only enters through coefficient decay.
-/
noncomputable section
open MeasureTheory Filter Topology
open scoped Classical
namespace Dynamics.Joint.Strip.Labels.Setting

variable {J U : Type} [MeasurableSpace U] (D : Setting J U) (μ : Measure U)

/-- The marked test without a rotation or a return-neighbourhood hypothesis. -/
inductive Analytic : Prop where
  | mk {Y : Type} [MeasurableSpace Y]
    (mf : Measurable D.f) (nf : ∀ u, 0 ≤ D.f u) (M : ℝ) (bf : ∀ u, D.f u ≤ M)
    (mark : ∀ u, D.I u)
    (piece : ∀ᵐ u ∂μ, 0 < D.f u → D.b D.i u = D.name u (mark u) ∧ D.patch D.i u)
    (ν : U → Measure Y) [∀ u, IsProbabilityMeasure (ν u)]
    (F : U → ℕ → Y → ℂ) (g : ∀ u, D.I u → Y → ℂ)
    (hM : 0 ≤ M) (mF : ∀ u n, Measurable (F u n)) (bF : ∀ u n y, ‖F u n y‖ ≤ M)
    (mg : ∀ u i, Measurable (g u i)) (bg : ∀ u i y, ‖g u i y‖ ≤ 1)
    (sq : ∀ᵐ u ∂μ, ∀ᵐ p ∂(ν u).prod (ν u), Tendsto (fun n => square (F u) n p) atTop (𝓝 0))
    (bound : ∀ᵐ u ∂μ, D.f u ≤ ‖∫ y, F u 0 y * g u (mark u) y ∂ν u‖)
    (move : ∀ᵐ u ∂μ, ∀ n : ℕ, ∃ (a : D.I u ≃+ D.I (D.T D.i n u)) (e : Y ≃ᵐ Y),
      MeasurePreserving e (ν u) (ν (D.T D.i n u)) ∧
      (∀ y, F (D.T D.i n u) 0 (e y) = F u n y) ∧
      ∀ i, D.name (D.T D.i n u) (a i) = D.S D.i n +ᵥ D.name u i ∧
        ∃ d : ℂ, ‖d‖ = 1 ∧ ∀ y, g (D.T D.i n u) (a i) (e y) = d * g u i y)

/-- Analytic input from a previously chosen rotation also works. -/
theorem forget_rotation (h : D.MarkedInput μ) : D.Analytic μ := by
  cases h with
  | mk _ _ _ mf nf M bf a piece ν F g hM mF bF mg bg sq bound move =>
    exact .mk mf nf M bf a piece ν F g hM mF bF mg bg sq bound move

variable [IsProbabilityMeasure μ]

/-- The pulled-back names form an infinite separated set. The
conclusion quantifies over all choices of small correction operators
on the strip and requires no return lift at this step. -/
theorem packed_mark (test : D.Analytic μ)
    (mp : ∀ n : ℤ, MeasurePreserving (D.T D.i n) μ μ)
    (add : ∀ k n u, D.T D.i (k+n) u = D.T D.i n (D.T D.i k u))
    (fin : ∀ᵐ u ∂μ, ∀ h, {i | D.name u i = h}.Finite) :
    ∀ᵐ u ∂μ, 0 < D.f u → ∀ R : ℤ → D.Q,
      (∀ v, D.strip D.i v → dist (R (D.C.q D.i * v.1) +ᵥ D.c D.i) (D.c D.i)
        < D.ε D.i / 20) →
      ((fun m : ℤ => (R (D.C.q D.i*m) - D.S D.i (D.C.q D.i*m)) +ᵥ D.b D.i u)
        '' {m | ∃ a, D.strip D.i (m,a)}).Infinite := by
  cases test with
  | mk mf nf M bf a piece ν F g hM mF bF mg bg sq bound move =>
    let T : ℕ → U → U := fun n => D.T D.i n
    let coeff := fun u (i : D.I u) (n : ℕ) => ‖∫ y, F u n y * g u i y ∂ν u‖
    have decay : ∀ᵐ u ∂μ, ∀ i, (∀ n, 0 ≤ coeff u i n) ∧
        Tendsto (Cesaro (coeff u i)) atTop (𝓝 0) := by
      filter_upwards [sq] with u hu i
      exact ⟨fun _ => norm_nonneg _,coefficient_decay (μ := ν u) hM
        (mF u) (bF u) hu (g u i) (mg u i) (bg u i)⟩
    have inf := infinite_return_names (μ := μ) T (fun n => mp _)
      (fun k n u => by simp only [T,Nat.cast_add,add]) (fun _ => (0:ℝ))
      measurable_const D.f mf nf M bf D.name fin coeff decay
    have good := ae_all_iff.mpr fun n : ℕ => (mp n).quasiMeasurePreserving.ae (piece.and bound)
    filter_upwards [inf,good,piece,move] with u hu ha hb ht active R small
    let w (n : ℕ) := D.b D.i (T n u)
    let A := {n : ℕ | 0 < D.f (T n u)}
    have carries (n : ℕ) :
        Carries (D.name u) (D.name (T n u)) (D.S D.i n) := by
      obtain ⟨e,_,_,_,he⟩ := ht n
      exact ⟨e,fun i => (he i).1⟩
    have sel (n : ℕ) (hn : n ∈ A) := ((ha n).1 hn).2
    refine strip_packing (D.S D.i) w A (D.b D.i u) (D.c D.i) (D.ε D.i)
      (D.ep _) (hb active).2.near (fun n hn => (sel n hn).near) ?_ ?_
      (D.C.θ D.i) (D.hr _) (D.C.pos _) R small
    · refine hu active 1 zero_lt_one Set.univ univ_mem _ ?_
      intro n _ _ hp
      obtain ⟨e,φ,he,hF,hg⟩ := ht n
      let i := e.symm (a (T n u))
      obtain ⟨hi,hphase⟩ := hg i
      rw [show e i = a (T n u) from e.apply_symm_apply _] at hi hphase
      refine ⟨i,⟨n,hp,?_⟩,(ha n).2.trans_eq (coefficient_back φ he _ _ _ _ hF hphase)⟩
      change -D.S D.i n +ᵥ D.b D.i (T n u) = D.name u i
      rw [((ha n).1 hp).1,hi,← add_vadd,neg_add_cancel,zero_vadd]
    · rintro _ ⟨n,hn,rfl⟩ _ ⟨m,hm,rfl⟩
      exact (carries n).isolated (sel n hn).sep _ ((carries m).back.maps (sel m hm).mem)

end Dynamics.Joint.Strip.Labels.Setting
