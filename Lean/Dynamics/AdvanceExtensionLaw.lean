import Mathlib.Probability.Martingale.Convergence

/-! Inverse limits of the product identities in §4, equation (9).
A plane test can use the entire inverse limit, including infinitely many stages.
We approximate it by conditioning on its own finite-stage plane. At a fixed
earlier stage the tower property and dominated convergence identify both sides.
Convergence of the martingale of these earlier conditional expectations then
identifies the conditional expectation for the joined field. -/

open MeasureTheory Filter Topology Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Saturation.Inverse

variable {Ω I : Type} {m : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  [Fintype I]

/-- Factorization on the upper field P, with the i-th plane R i
projected onto its own parameter field Q i. -/
def ProductLaw (μ : @Measure Ω m) (P : MeasurableSpace Ω)
    (R Q : I → MeasurableSpace Ω) : Prop :=
  ∀ F : I → Ω → ℝ, (∀ i, StronglyMeasurable[R i] (F i)) →
    (∀ i, ∃ C : ℝ, ∀ᵐ x ∂μ, ‖F i x‖ ≤ C) →
    μ[(∏ i, F i) | P] =ᵐ[μ] ∏ i, μ[F i | Q i]

theorem ce_bound {f : Ω → ℝ} {C : ℝ} {H : MeasurableSpace Ω} (hH : H ≤ m)
    (hf : Integrable f μ) (hb : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) :
    ∀ᵐ x ∂μ, ‖(μ[f|H]) x‖ ≤ C := by
  have lo : (fun _ => -C) ≤ᵐ[μ] f :=
    hb.mono fun _ h => (abs_le.mp (by rwa [← Real.norm_eq_abs])).1
  have hi : f ≤ᵐ[μ] fun _ => C :=
    hb.mono fun _ h => (abs_le.mp (by rwa [← Real.norm_eq_abs])).2
  have l := condExp_mono (m := H) (integrable_const _) hf lo
  have u := condExp_mono (m := H) hf (integrable_const _) hi
  rw [condExp_const hH] at l u
  filter_upwards [l,u] with x hx hy
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨hx,hy⟩

variable {F : I → Ω → ℝ} {C : I → ℝ}

theorem prod_ce_bound (H : I → MeasurableSpace Ω) (hH : ∀ i, H i ≤ m)
    (hf : ∀ i, Integrable (F i) μ) (hb : ∀ i, ∀ᵐ x ∂μ, ‖F i x‖ ≤ C i) :
    ∀ᵐ x ∂μ, ‖(∏ i, μ[F i | H i]) x‖ ≤ ∏ i, C i := by
  have h : ∀ᵐ x ∂μ, ∀ i, ‖(μ[F i|H i]) x‖ ≤ C i :=
    ae_all_iff.mpr fun i => ce_bound (hH i) (hf i) (hb i)
  filter_upwards [h] with x hx
  rw [Finset.prod_apply,norm_prod]
  exact prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => hx i)

theorem prod_ce_int (H : I → MeasurableSpace Ω) (hH : ∀ i, H i ≤ m)
    (hf : ∀ i, Integrable (F i) μ) (hb : ∀ i, ∀ᵐ x ∂μ, ‖F i x‖ ≤ C i) :
    Integrable (∏ i, μ[F i | H i]) μ :=
  (integrable_const (∏ i, C i)).mono'
    (Finset.stronglyMeasurable_prod' _ (fun i _ =>
      stronglyMeasurable_condExp.mono (hH i))).aestronglyMeasurable
    (prod_ce_bound H hH hf hb)

theorem prod_ce_tendsto (H : I → Filtration ℕ m) (F : I → Ω → ℝ) :
    ∀ᵐ x ∂μ, Tendsto (fun n => (∏ i, μ[F i|H i n]) x) atTop
      (𝓝 ((∏ i, μ[F i|⨆ n, H i n]) x)) := by
  have ht : ∀ᵐ x ∂μ, ∀ i, Tendsto (fun n => (μ[F i|H i n]) x) atTop
      (𝓝 ((μ[F i|⨆ n, H i n]) x)) :=
    ae_all_iff.mpr fun i => tendsto_ae_condExp (ℱ := H i) (F i)
  filter_upwards [ht] with x hx
  simp only [Finset.prod_apply]
  exact tendsto_finset_prod _ fun i _ => hx i

/-- For the same observations, two families of projections giving the
same conditional products at stage n give these same products in the limit.
The three filtrations need not coincide. -/
theorem cond_products_limit (P : Filtration ℕ m) (R Q : I → Filtration ℕ m)
    (hf : ∀ i, Integrable (F i) μ) (hb : ∀ i, ∀ᵐ x ∂μ, ‖F i x‖ ≤ C i)
    (stage : ∀ n, μ[(∏ i, μ[F i|R i n]) | P n] =ᵐ[μ] μ[(∏ i, μ[F i|Q i n]) | P n]) :
    μ[(∏ i, μ[F i|⨆ n, R i n]) | ⨆ n, P n] =ᵐ[μ]
      μ[(∏ i, μ[F i|⨆ n, Q i n]) | ⨆ n, P n] := by
  let V (H : I → Filtration ℕ m) (n : ℕ) := ∏ i, μ[F i|H i n]
  let W (H : I → Filtration ℕ m) := ∏ i, μ[F i|⨆ n, H i n]
  have vi (H : I → Filtration ℕ m) (n : ℕ) : Integrable (V H n) μ :=
    prod_ce_int _ (fun i => (H i).le n) hf hb
  have vb (H : I → Filtration ℕ m) (n : ℕ) :
      ∀ᵐ x ∂μ, ‖V H n x‖ ≤ ∏ i, C i :=
    prod_ce_bound _ (fun i => (H i).le n) hf hb
  have fix (k : ℕ) : μ[W R|P k] =ᵐ[μ] μ[W Q|P k] := by
    have lim (H : I → Filtration ℕ m) :
        ∀ᵐ x ∂μ, Tendsto (fun n => V H (n+k) x) atTop (𝓝 (W H x)) :=
      (prod_ce_tendsto H F).mono fun _ hx => hx.comp (tendsto_add_atTop_nat k)
    refine tendsto_condExp_unique (fun n => V R (n+k)) (fun n => V Q (n+k)) _ _
      (fun _ => vi _ _) (fun _ => vi _ _) (lim R) (lim Q)
      _ (integrable_const (∏ i, C i)) _ (integrable_const (∏ i, C i))
      (fun _ => vb _ _) (fun _ => vb _ _) ?_
    intro n
    have tower (f : Ω → ℝ) : μ[μ[f|P (n+k)]|P k] =ᵐ[μ] μ[f|P k] :=
      condExp_condExp_of_le (P.mono (Nat.le_add_left k n)) (P.le _)
    exact (tower _).symm.trans ((condExp_congr_ae (stage (n+k))).trans (tower _))
  have hf_all : ∀ᵐ x ∂μ, ∀ k, μ[W R|P k] x = μ[W Q|P k] x := ae_all_iff.mpr fix
  filter_upwards [hf_all,tendsto_ae_condExp (ℱ := P) (μ := μ) (W R),
    tendsto_ae_condExp (ℱ := P) (μ := μ) (W Q)] with x hx hr hq
  exact tendsto_nhds_unique (hr.congr hx) hq

/-- Both lines of (9) for all bounded tests on the limit planes, with
no cylinder assumption on the final tests. The one-plane specialization
is the corresponding conditional face identity. -/
theorem ProductLaw.limit (P : Filtration ℕ m) (R Q : I → Filtration ℕ m)
    (qr : ∀ i n, Q i n ≤ R i n) (qp : ∀ i n, Q i n ≤ P n)
    (stage : ∀ n, ProductLaw μ (P n) (fun i => R i n) (fun i => Q i n)) :
    ProductLaw μ (⨆ n, P n) (fun i => ⨆ n, R i n) (fun i => ⨆ n, Q i n) := by
  intro F hm hb
  choose C hc using hb
  have hf (i) : Integrable (F i) μ :=
    (integrable_const (C i)).mono'
      ((hm i).mono (iSup_le (R i).le)).aestronglyMeasurable (hc i)
  have fixed (H : I → MeasurableSpace Ω) (T : MeasurableSpace Ω) (ht : T ≤ m)
      (h : ∀ i, H i ≤ T) :
      μ[(∏ i, μ[F i|H i])|T] = ∏ i, μ[F i|H i] :=
    condExp_of_stronglyMeasurable ht
      (Finset.stronglyMeasurable_prod' _ (fun i _ => stronglyMeasurable_condExp.mono (h i)))
      (prod_ce_int _ (fun i => (h i).trans ht) hf hc)
  have hs (n) : μ[(∏ i, μ[F i|R i n]) | P n] =ᵐ[μ] μ[(∏ i, μ[F i|Q i n]) | P n] := by
    rw [fixed _ _ (P.le n) (fun i => qp i n)]
    refine (stage n (fun i => μ[F i|R i n]) (fun _ => stronglyMeasurable_condExp)
      (fun i => ⟨C i,ce_bound ((R i).le n) (hf i) (hc i)⟩)).trans ?_
    have eq : ∀ᵐ x ∂μ, ∀ i, (μ[μ[F i|R i n]|Q i n]) x = μ[F i|Q i n] x :=
      ae_all_iff.mpr fun i => condExp_condExp_of_le (qr i n) ((R i).le n)
    filter_upwards [eq] with x hx
    simp only [Finset.prod_apply]
    exact prod_congr rfl fun i _ => hx i
  have hl := cond_products_limit P R Q hf hc hs
  have eq (i) : μ[F i|⨆ n, R i n] = F i :=
    condExp_of_stronglyMeasurable (iSup_le (R i).le) (hm i) (hf i)
  rw [fixed (fun i => ⨆ n, Q i n) _ (iSup_le P.le)
    (fun i => iSup_mono (qp i))] at hl
  simpa only [eq] using hl

end Dynamics.JointRotation.Join.Saturation.Inverse
