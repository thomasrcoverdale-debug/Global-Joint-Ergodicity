import Dynamics.NextDistalModule
import Dynamics.AdvanceExtensionProduct
import Dynamics.AdvanceExtensionTime
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-! # Relative disjointness at a compact step

The compactness hypothesis concerns only the orbits of events in the
upper field. Their indicators are approximable uniformly in time in L¹
by a finite family of L² vectors with varying lower-field coefficients.
It imposes no independence with the planes, and no bound on the ranks
as the accuracy increases. -/
noncomputable section
open MeasureTheory Filter Topology Finset
open scoped Classical
namespace Dynamics.JointRotation.Join.Saturation.Inverse.Relative
variable {Ω : Type} {K H : MeasurableSpace Ω} {m : MeasurableSpace Ω} {μ : Measure Ω}
  {T : ℕ → Ω → Ω} {f : Ω → ℝ}

/-- The covering form of relative compactness, allowing finite sums of
lower-field multiples of a fixed list of vectors. -/
def CompactOver (μ : @Measure Ω m) (T : ℕ → Ω → Ω) (K H : MeasurableSpace Ω) : Prop :=
  ∀ s : Set Ω, MeasurableSet[H] s → ∀ ε : ℝ, 0 < ε →
    ∃ d : ℕ, ∃ w : Fin d → Ω → ℝ, ∃ a : ℕ → Fin d → Ω → ℝ,
      (∀ j, MemLp (w j) 2 μ) ∧
      (∀ n j, StronglyMeasurable[K] (a n j)) ∧
      (∀ n j, ∀ᵐ x ∂μ, ‖a n j x‖ ≤ 1) ∧
      ∀ n, (∫ x, ‖s.indicator (fun _ => (1:ℝ)) (T n x) -
        ∑ j, a n j x * w j x‖ ∂μ) ≤ ε

theorem test_estimate {b c : Ω → ℝ} {C : ℝ}
    (hf : StronglyMeasurable[m] f) (fb : ∀ᵐ x ∂μ, ‖f x‖ ≤ C)
    (hb : Integrable b μ) (hc : Integrable c μ) :
    |∫ x, f x * b x ∂μ| ≤ |∫ x, f x * c x ∂μ| + C * ∫ x, ‖b x - c x‖ ∂μ := by
  have hb' := hb.bdd_mul' hf.aestronglyMeasurable fb
  have hc' := hc.bdd_mul' hf.aestronglyMeasurable fb
  refine sub_le_iff_le_add'.mp ((abs_sub_abs_le_abs_sub _ _).trans ?_)
  rw [← integral_sub hb' hc', ← Real.norm_eq_abs, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono_ae (hb'.sub hc').norm ((hb.sub hc).norm.const_mul C) ?_)
  filter_upwards [fb] with x hx
  simp only [← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

variable [IsFiniteMeasure μ]

theorem RowMix.orthogonal (mix : RowMix μ T K f) (hk : K ≤ m) (hh : H ≤ m)
    (ht : ∀ n, MeasurePreserving (T n) μ μ)
    (compact : CompactOver μ T K H)
    (hf : StronglyMeasurable[m] f) (hb : ∃ C : ℝ, ∀ᵐ x ∂μ, ‖f x‖ ≤ C) :
    μ[f|H] =ᵐ[μ] 0 := by
  obtain ⟨D,hd⟩ := hb
  let C := |D| + 1
  have cp : 0 < C := by unfold C; positivity
  have fb : ∀ᵐ x ∂μ, ‖f x‖ ≤ C :=
    hd.mono fun _ h => (h.trans (le_abs_self _)).trans (le_add_of_nonneg_right zero_le_one)
  have fi := (integrable_const C).mono' hf.aestronglyMeasurable fb
  refine (ae_eq_condExp_of_forall_setIntegral_eq hh fi
    (fun _ _ _ => integrable_zero _ _ _) ?_ aestronglyMeasurable_zero).symm
  intro s hs _
  simp only [Pi.zero_apply,integral_zero]
  symm
  apply Decays.const
  apply Decays.approx
  intro δ hδ
  obtain ⟨d,w,a,hw,ha,ba,approx⟩ := compact s hs (δ/C) (by positivity)
  let g (n : ℕ) (j : Fin d) := ∫ x, a n j x * f (T n x) * w j x ∂μ
  refine ⟨_, Decays.sum univ g (fun j => mix.weighted hk ht hf cp.le fb
    (fun n => ha n j) (fun n => ba n j) (hw j)),fun n => ?_⟩
  let b : Ω → ℝ := s.indicator (fun _ => (1:ℝ)) ∘ T n
  let v (j : Fin d) (x : Ω) := a n j x * w j x
  let c (x : Ω) := ∑ j, v j x
  have ib : Integrable b μ := by
    have bm : StronglyMeasurable[m] b :=
      (stronglyMeasurable_const.indicator (hh _ hs)).comp_measurable (ht n).measurable
    refine (integrable_const (1:ℝ)).mono' bm.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    exact (norm_indicator_le_norm_self (fun _ => (1:ℝ)) (T n x)).trans norm_one.le
  have iv (j) : Integrable (v j) μ := ((hw j).integrable (by norm_num)).bdd_mul'
    ((ha n j).mono hk).aestronglyMeasurable (ba n j)
  have ic : Integrable c μ := integrable_finset_sum _ (fun j _ => iv j)
  have fm := hf.comp_measurable (ht n).measurable
  have bt : ∀ᵐ x ∂μ, ‖(f ∘ T n) x‖ ≤ C :=
    (ht n).quasiMeasurePreserving.tendsto_ae.eventually fb
  have trans : (∫ x in s, f x ∂μ) = ∫ x, (f ∘ T n) x * b x ∂μ := by
    have eq := integral_map (μ := μ) (ht n).measurable.aemeasurable
      (hf.indicator (hh _ hs)).aestronglyMeasurable
    rw [(ht n).map_eq, integral_indicator (hh _ hs)] at eq
    rw [eq]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : T n x ∈ s <;> simp [b,hx]
  have expand : (∫ x, (f ∘ T n) x * c x ∂μ) = ∑ j, g n j := by
    simp only [c, Finset.mul_sum]
    rw [integral_finset_sum _ (fun j _ => (iv j).bdd_mul' fm.aestronglyMeasurable bt)]
    refine sum_congr rfl fun j _ => integral_congr_ae ?_
    filter_upwards with x
    simp only [v, Function.comp_apply]
    ring
  rw [trans, ← expand]
  refine (test_estimate fm bt ib ic).trans (add_le_add_left ?_ _)
  exact (le_div_iff₀' cp).mp (approx n)

end Dynamics.JointRotation.Join.Saturation.Inverse.Relative
end

/-! # Relative weak mixing of centered tensors

Only one coordinate needs to be centered. A product law for arbitrary
bounded plane tests transfers the single-coordinate Cesàro estimate to
a row estimate over the conditioning field. -/
noncomputable section
open MeasureTheory Filter Topology Finset
open scoped Classical
namespace Dynamics.JointRotation.Join.Saturation.Inverse.Relative
variable {Ω I : Type} {K R₀ Q₀ : MeasurableSpace Ω} {R Q : I → MeasurableSpace Ω}
  {m : MeasurableSpace Ω} {μ : Measure Ω} {T : ℕ → Ω → Ω}

def WeakOver (μ : @Measure Ω m) (T : ℕ → Ω → Ω) (R Q : MeasurableSpace Ω) : Prop :=
  ∀ f g : Ω → ℝ, StronglyMeasurable[R] f → StronglyMeasurable[R] g →
    (∃ C : ℝ, ∀ᵐ x ∂μ, ‖f x‖ ≤ C) → (∃ C : ℝ, ∀ᵐ x ∂μ, ‖g x‖ ≤ C) →
    μ[f|Q] =ᵐ[μ] 0 → Decays (fun n => ∫ x, ‖μ[(f ∘ T n) * g|Q] x‖ ∂μ)

/-- The standard squared L² correlation criterion suffices. -/
theorem WeakOver.of_squares [IsProbabilityMeasure μ]
    (sq : ∀ f g : Ω → ℝ, StronglyMeasurable[R₀] f → StronglyMeasurable[R₀] g →
      (∃ C : ℝ, ∀ᵐ x ∂μ, ‖f x‖ ≤ C) → (∃ C : ℝ, ∀ᵐ x ∂μ, ‖g x‖ ≤ C) →
      μ[f|Q₀] =ᵐ[μ] 0 →
      (∀ n, MemLp μ[(f ∘ T n) * g|Q₀] 2 μ) ∧
      Tendsto (fun N : ℕ => (N:ℝ)⁻¹ *
        ∑ n ∈ range N, ∫ x, ‖μ[(f ∘ T n) * g|Q₀] x‖ ^ 2 ∂μ) atTop (𝓝 0)) :
    WeakOver μ T R₀ Q₀ := by
  intro f g hf hg bf bg cf
  obtain ⟨hi,hlim⟩ := sq f g hf hg bf bg cf
  let p (n) := μ[(f ∘ T n) * g|Q₀]
  let d (n) := ∫ x, ‖p n x‖ ^ 2 ∂μ
  have dn (n) : 0 ≤ d n := integral_nonneg fun _ => sq_nonneg _
  have hd : Decays d := by
    apply Decays.of_limit
    simp_rw [fun n => abs_of_nonneg (dn n)]
    exact hlim
  apply Decays.approx
  intro δ hδ
  refine ⟨_,hd.mul δ⁻¹,fun n => ?_⟩
  rw [abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _),
    abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hδ.le) (dn _))]
  have tip : Integrable (fun x => ‖p n x‖ ^ 2) μ := by
    simp only [pow_two]
    exact (hi n).norm.integrable_mul (hi n).norm
  have bound : (∫ x, ‖p n x‖ ∂μ) ≤ ∫ x, δ⁻¹ * ‖p n x‖ ^ 2 + δ ∂μ := by
    refine integral_mono integrable_condExp.norm ((tip.const_mul _).add (integrable_const _))
      (fun x => ?_)
    change ‖p n x‖ ≤ δ⁻¹ * ‖p n x‖ ^ 2 + δ
    rw [← sub_le_iff_le_add,le_inv_mul_iff₀ hδ]
    nlinarith [sq_nonneg (‖p n x‖ - δ),mul_nonneg hδ.le (norm_nonneg (p n x))]
  rw [integral_add (tip.const_mul _) (integrable_const _),integral_const_mul] at bound
  simpa only [integral_const,measureReal_univ_eq_one,one_smul] using bound

variable [Fintype I]

/-- Equality after further conditioning on an arbitrary field. Unlike a
product law, this makes sense before the field contains all the Q i. -/
def Agreement (μ : @Measure Ω m) (K : MeasurableSpace Ω)
    (R Q : I → MeasurableSpace Ω) : Prop :=
  ∀ F : I → Ω → ℝ, (∀ i, StronglyMeasurable[R i] (F i)) →
    (∀ i, ∃ C : ℝ, ∀ᵐ x ∂μ, ‖F i x‖ ≤ C) →
    μ[(∏ i,F i)|K] =ᵐ[μ] μ[(∏ i,μ[F i|Q i])|K]

variable [IsFiniteMeasure μ]

theorem Agreement.of_product {B : MeasurableSpace Ω} (law : ProductLaw μ B R Q)
    (kb : K ≤ B) (bm : B ≤ m) : Agreement μ K R Q := by
  intro F hf hb
  exact (condExp_condExp_of_le kb bm).symm.trans (condExp_congr_ae (law F hf hb))

theorem Agreement.to_product (law : Agreement μ K R Q) (hr : ∀ i, R i ≤ m)
    (qk : ∀ i,Q i ≤ K) (hk : K ≤ m) : ProductLaw μ K R Q := by
  intro F hf hb
  choose C hc using hb
  have hi (i) := (integrable_const (C i)).mono'
    ((hf i).mono (hr i)).aestronglyMeasurable (hc i)
  have h := law F hf (fun i => ⟨_,hc i⟩)
  rwa [condExp_of_stronglyMeasurable hk
    (Finset.stronglyMeasurable_prod' _ (fun i _ => stronglyMeasurable_condExp.mono (qk i)))
    (prod_ce_int Q (fun i => (qk i).trans hk) hi hc)] at h

theorem tensor_bound {F : I → Ω → ℝ} {C : I → ℝ}
    (law : Agreement μ K R Q) (hr : ∀ i, R i ≤ m) (hq : ∀ i, Q i ≤ m)
    (hf : ∀ i, StronglyMeasurable[R i] (F i)) (hb : ∀ i, ∀ᵐ x ∂μ, ‖F i x‖ ≤ C i)
    (l : I) : (∫ x, ‖μ[(∏ i,F i)|K] x‖ ∂μ) ≤
      (∏ i ∈ univ.erase l, C i) * ∫ x, ‖μ[F l|Q l] x‖ ∂μ := by
  have hi (i) := (integrable_const (C i)).mono'
    ((hf i).mono (hr i)).aestronglyMeasurable (hb i)
  have b (i) := ce_bound (hq i) (hi i) (hb i)
  have eq := law F hf (fun i => ⟨C i,hb i⟩)
  have en : (fun x => ‖μ[(∏ i,F i)|K] x‖) =ᵐ[μ]
      fun x => ‖μ[(∏ i,μ[F i|Q i])|K] x‖ := by
    filter_upwards [eq] with x hx
    rw [hx]
  rw [integral_congr_ae en]
  have contract : (∫ x, ‖μ[(∏ i,μ[F i|Q i])|K] x‖ ∂μ) ≤
      ∫ x, ‖(∏ i,μ[F i|Q i]) x‖ ∂μ := by
    simp only [Real.norm_eq_abs]
    exact integral_abs_condExp_le _
  rw [← integral_const_mul]
  refine contract.trans (integral_mono_ae (prod_ce_int Q hq hi hb).norm
    (integrable_condExp.norm.const_mul _) ?_)
  filter_upwards [ae_all_iff.mpr b] with x hx
  rw [Finset.prod_apply,norm_prod, ← prod_erase_mul _ _ (mem_univ l)]
  exact mul_le_mul_of_nonneg_right
    (prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => hx i)) (norm_nonneg _)

theorem tensor_rows (law : Agreement μ K R Q)
    (ht : ∀ n, MeasurePreserving (T n) μ μ) (hr : ∀ i, R i ≤ m) (hq : ∀ i, Q i ≤ m)
    (stable : ∀ i n, @Measurable Ω Ω (R i) (R i) (T n))
    {F : I → Ω → ℝ} (hf : ∀ i, StronglyMeasurable[R i] (F i))
    (hb : ∀ i, ∃ C : ℝ, ∀ᵐ x ∂μ, ‖F i x‖ ≤ C)
    {l : I} (weak : WeakOver μ T (R l) (Q l)) (center : μ[F l|Q l] =ᵐ[μ] 0) :
    RowMix μ T K (∏ i,F i) := by
  intro k
  choose C hc using hb
  have bt (i n) : ∀ᵐ x ∂μ, ‖(F i ∘ T n) x‖ ≤ C i :=
    (ht n).quasiMeasurePreserving.tendsto_ae.eventually (hc i)
  have mt (i n) := (hf i).comp_measurable (stable i n)
  have h := weak (F l) (F l ∘ T k) (hf l) (mt l k) ⟨_,hc l⟩ ⟨_,bt l k⟩ center
  refine (h.mul (∏ i ∈ univ.erase l, C i * C i)).mono fun n => ?_
  let G (i) := (F i ∘ T n) * (F i ∘ T k)
  have gm (i) : StronglyMeasurable[R i] (G i) := (mt i n).mul (mt i k)
  have gb (i) : ∀ᵐ x ∂μ, ‖G i x‖ ≤ C i * C i := by
    filter_upwards [bt i n,bt i k] with x hx hy
    simp only [G,Pi.mul_apply,norm_mul]
    exact mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx)
  have eq : ((∏ i,F i) ∘ T n) * ((∏ i,F i) ∘ T k) = ∏ i,G i := by
    funext x
    simp only [G,Pi.mul_apply, Function.comp_apply,Finset.prod_apply,prod_mul_distrib]
  rw [eq, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  exact (tensor_bound (C := fun i => C i * C i) law hr hq gm gb l).trans (le_abs_self _)
end Dynamics.JointRotation.Join.Saturation.Inverse.Relative
end

/-! # Transport of single-plane relative weak mixing

One may verify the relative mixing hypothesis on the genuine lower
system. Measurable factorization, conditional expectation pullback and
change of variables give it on each plane at the next level. -/

noncomputable section
open MeasureTheory Filter
open scoped Classical
namespace Dynamics.JointRotation.Join.Saturation.Inverse.Relative
variable {Ω Y : Type} {Q : MeasurableSpace Y} [m : MeasurableSpace Ω] [r : MeasurableSpace Y]
  {μ : Measure Ω} {ν : Measure Y} {p : Ω → Y}
  {T : ℕ → Ω → Ω} {S : ℕ → Y → Y}

omit m in
theorem stable_comap (hs : ∀ n, Measurable (S n)) (eq : ∀ n, p ∘ T n = S n ∘ p) :
    ∀ n, Measurable[r.comap p,r.comap p] (T n) := by
  rintro n _ ⟨s,hm,rfl⟩
  exact ⟨(S n) ⁻¹' s, hs n hm, by rw [← Set.preimage_comp, ← Set.preimage_comp, eq]⟩

theorem bound_pull (hp : MeasurePreserving p μ ν) {g : Y → ℝ} (hg : StronglyMeasurable g)
    {C : ℝ} (hb : ∀ᵐ x ∂μ, ‖(g ∘ p) x‖ ≤ C) :
    ∀ᵐ y ∂ν, ‖g y‖ ≤ C := by
  have ms : MeasurableSet {y | ‖g y‖ ≤ C} :=
    measurableSet_le hg.measurable.norm measurable_const
  rw [← hp.map_eq,ae_map_iff hp.measurable.aemeasurable ms]
  exact hb

theorem zero_pull (hp : MeasurePreserving p μ ν) {g : Y → ℝ} (hg : StronglyMeasurable g)
    (hz : (g ∘ p) =ᵐ[μ] 0) : g =ᵐ[ν] 0 := by
  have ms : MeasurableSet {y | g y = (0 : Y → ℝ) y} :=
    measurableSet_eq_fun hg.measurable measurable_const
  change ∀ᵐ y ∂ν, g y = (0 : Y → ℝ) y
  rw [← hp.map_eq,ae_map_iff hp.measurable.aemeasurable ms]
  exact hz

variable [IsProbabilityMeasure ν] [IsFiniteMeasure μ]

theorem WeakOver.pull (mix : WeakOver ν S r Q) (hq : Q ≤ r)
    (hp : MeasurePreserving p μ ν) (hs : ∀ n, MeasurePreserving (S n) ν ν)
    (eq : ∀ n, p ∘ T n = S n ∘ p) :
    WeakOver μ T (r.comap p) (Q.comap p) := by
  intro f g hf hg bf bg center
  obtain ⟨u,hu,rfl⟩ := StronglyMeasurable.exists_eq_measurable_comp (mY := r) (f := p) hf
  obtain ⟨v,hv,rfl⟩ := StronglyMeasurable.exists_eq_measurable_comp (mY := r) (f := p) hg
  obtain ⟨A,hA⟩ := bf
  obtain ⟨B,hB⟩ := bg
  have bu := bound_pull hp hu hA
  have bv := bound_pull hp hv hB
  have iu := (integrable_const A).mono' hu.aestronglyMeasurable bu
  have iv := (integrable_const B).mono' hv.aestronglyMeasurable bv
  let D : Level := {X := Y, μ := ν, H := Q, sub := hq}
  have cu : ν[u|Q] =ᵐ[ν] 0 := by
    have ce : (ν[u|Q]) ∘ p =ᵐ[μ] 0 := (transfer_ce (B := D) hp hq iu).symm.trans center
    exact zero_pull hp (stronglyMeasurable_condExp.mono hq) ce
  refine (mix u v hu hv ⟨_,bu⟩ ⟨_,bv⟩ cu).mono fun n => ?_
  have hs' := hu.comp_measurable (hs n).measurable
  have bt : ∀ᵐ y ∂ν, ‖(u ∘ S n) y‖ ≤ A :=
    (hs n).quasiMeasurePreserving.tendsto_ae.eventually bu
  let w := (u ∘ S n) * v
  have iw : Integrable w ν := iv.bdd_mul' hs'.aestronglyMeasurable bt
  have ce : μ[w ∘ p|Q.comap p] =ᵐ[μ] (ν[w|Q]) ∘ p :=
    transfer_ce (B := D) hp hq iw
  have e : ((u ∘ p) ∘ T n) * (v ∘ p) = w ∘ p := by
    funext x
    change u (p (T n x)) * v (p x) = u (S n (p x)) * v (p x)
    rw [show p (T n x) = S n (p x) from congrFun (eq n) x]
  have im := integral_map (μ := μ) hp.measurable.aemeasurable
    ((stronglyMeasurable_condExp (f := w) (μ := ν) (m := Q)).mono hq).norm.aestronglyMeasurable
  rw [hp.map_eq] at im
  have en : (fun x => ‖μ[w ∘ p|Q.comap p] x‖) =ᵐ[μ]
      fun x => ‖ν[w|Q] (p x)‖ := by
    filter_upwards [ce] with x hx
    exact congrArg (fun z : ℝ => ‖z‖) hx
  rw [e,integral_congr_ae en]
  exact le_of_eq (congrArg abs im.symm)

end Dynamics.JointRotation.Join.Saturation.Inverse.Relative
end


/-! # Conditional product identities through a distal tower

We prove the second line of (9) for all bounded plane tests whenever
the single planes are weakly mixing over their parameter fields and the
upper field is obtained by compact extensions and countable increasing
joins, starting from a subfield of the old conditioning field. The induction retains agreement
after conditioning, only requiring inclusion of the parameter fields at
the final step.
At each successor stage it recovers the necessary correlation estimates
directly from the identity at the previous stage. -/
noncomputable section
open MeasureTheory Filter Topology Finset
open scoped Classical
namespace Dynamics.JointRotation.Join.Saturation.Inverse
namespace Relative
variable {Ω I : Type} {B K H : MeasurableSpace Ω} {R Q : I → MeasurableSpace Ω}
  {m : MeasurableSpace Ω} {μ : Measure Ω} {T : ℕ → Ω → Ω}

/-- No bound on the number of successor steps. At limit stages the
generating filtration can have stages of unbounded countable rank. -/
inductive Tower (μ : @Measure Ω m) (T : ℕ → Ω → Ω) (B : MeasurableSpace Ω) :
    MeasurableSpace Ω → Prop where
  | base : Tower μ T B B
  | step {K H} : Tower μ T B K → K ≤ H → H ≤ m → CompactOver μ T K H → Tower μ T B H
  | limit (L : Filtration ℕ m) : (∀ n, Tower μ T B (L n)) → Tower μ T B (⨆ n, L n)

theorem Tower.bounds (h : Tower μ T B H) (hb : B ≤ m) : B ≤ H ∧ H ≤ m := by
  induction h with
  | base => exact ⟨le_rfl,hb⟩
  | step _ lo hi _ ih => exact ⟨ih.1.trans lo, hi⟩
  | limit L _ ih => exact ⟨(ih 0).1.trans (le_iSup L 0),iSup_le L.le⟩

variable [Fintype I] [IsFiniteMeasure μ]

omit [IsFiniteMeasure μ] in
theorem prod_bounded {F : I → Ω → ℝ} (hb : ∀ i, ∃ C : ℝ, ∀ᵐ x ∂μ, ‖F i x‖ ≤ C) :
    ∃ C : ℝ, ∀ᵐ x ∂μ, ‖(∏ i,F i) x‖ ≤ C := by
  choose C hc using hb
  refine ⟨∏ i,C i,?_⟩
  filter_upwards [ae_all_iff.mpr hc] with x hx
  rw [Finset.prod_apply,norm_prod]
  exact prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => hx i)

theorem integrable_tensor {F : I → Ω → ℝ} (hf : ∀ i, StronglyMeasurable[m] (F i))
    (hb : ∀ i, ∃ C : ℝ, ∀ᵐ x ∂μ, ‖F i x‖ ≤ C) : Integrable (∏ i,F i) μ := by
  obtain ⟨C,h⟩ := prod_bounded hb
  exact (integrable_const C).mono'
    (Finset.stronglyMeasurable_prod' _ fun i _ => hf i).aestronglyMeasurable h

/-- Replacing a single coordinate by its conditional expectation leaves
the upper conditional expectation unchanged if centered tensors vanish. -/
theorem replace_one (hr : ∀ i, R i ≤ m) (qr : ∀ i, Q i ≤ R i)
    (kill : ∀ (G : I → Ω → ℝ), (∀ i, StronglyMeasurable[R i] (G i)) →
      (∀ i, ∃ C : ℝ, ∀ᵐ x ∂μ, ‖G i x‖ ≤ C) →
      ∀ i, μ[G i|Q i] =ᵐ[μ] 0 → μ[(∏ j,G j)|H] =ᵐ[μ] 0)
    {F G : I → Ω → ℝ} (mf : ∀ i, StronglyMeasurable[R i] (F i))
    (mg : ∀ i, StronglyMeasurable[R i] (G i))
    (bf : ∀ i, ∃ C : ℝ, ∀ᵐ x ∂μ, ‖F i x‖ ≤ C)
    (bg : ∀ i, ∃ C : ℝ, ∀ᵐ x ∂μ, ‖G i x‖ ≤ C)
    (l : I) (same : ∀ i, i ≠ l → F i = G i) (proj : G l = μ[F l|Q l]) :
    μ[(∏ j,F j)|H] =ᵐ[μ] μ[(∏ j,G j)|H] := by
  let V (i) := if i = l then F i - G i else F i
  have vl : V l = F l - G l := if_pos rfl
  have vo (i) (h : i ≠ l) : V i = F i := if_neg h
  have mv (i) : StronglyMeasurable[R i] (V i) := by
    by_cases h : i = l
    · subst i
      rw [vl]
      exact (mf _).sub (mg _)
    · rw [vo i h]
      exact mf i
  have bv (i) : ∃ C : ℝ, ∀ᵐ x ∂μ, ‖V i x‖ ≤ C := by
    by_cases h : i = l
    · subst i
      obtain ⟨a,ha⟩ := bf l
      obtain ⟨b,hb⟩ := bg l
      refine ⟨a+b,?_⟩
      rw [vl]
      filter_upwards [ha,hb] with x hx hy
      exact (norm_sub_le _ _).trans (add_le_add hx hy)
    · rw [vo i h]
      exact bf i
  have cent : μ[V l|Q l] =ᵐ[μ] 0 := by
    obtain ⟨a,ha⟩ := bf l
    have fi := (integrable_const a).mono' ((mf l).mono (hr l)).aestronglyMeasurable ha
    rw [vl,proj]
    refine (condExp_sub fi integrable_condExp (Q l)).trans ?_
    rw [condExp_of_stronglyMeasurable ((qr l).trans (hr l)) stronglyMeasurable_condExp
      integrable_condExp,sub_self]
  have pv : (∏ i,V i) = (∏ i,F i) - (∏ i,G i) := by
    have vf : (∏ i ∈ univ.erase l,V i) = ∏ i ∈ univ.erase l,F i :=
      prod_congr rfl fun i hi => vo i (mem_erase.mp hi).1
    have fg : (∏ i ∈ univ.erase l,F i) = ∏ i ∈ univ.erase l,G i :=
      prod_congr rfl fun i hi => same i (mem_erase.mp hi).1
    rw [← mul_prod_erase _ V (mem_univ l),← mul_prod_erase _ F (mem_univ l),
      ← mul_prod_erase _ G (mem_univ l),vl,vf,fg,sub_mul]
  have h := kill V mv bv l cent
  rw [pv] at h
  have z := (condExp_sub
    (integrable_tensor (fun i => (mf i).mono (hr i)) bf)
    (integrable_tensor (fun i => (mg i).mono (hr i)) bg) H).symm.trans h
  filter_upwards [z] with x hx
  exact sub_eq_zero.mp hx

theorem lift_compact (law : Agreement μ K R Q)
    (ht : ∀ n, MeasurePreserving (T n) μ μ)
    (hr : ∀ i, R i ≤ m) (qr : ∀ i, Q i ≤ R i)
    (stable : ∀ i n, @Measurable Ω Ω (R i) (R i) (T n))
    (weak : ∀ i, WeakOver μ T (R i) (Q i))
    (hk : K ≤ m) (hh : H ≤ m) (compact : CompactOver μ T K H) :
    Agreement μ H R Q := by
  intro F mf bf
  have hq (i) := (qr i).trans (hr i)
  have kill (G : I → Ω → ℝ) (mg : ∀ i, StronglyMeasurable[R i] (G i))
      (bg : ∀ i, ∃ C : ℝ, ∀ᵐ x ∂μ, ‖G i x‖ ≤ C)
      (i) (c : μ[G i|Q i] =ᵐ[μ] 0) : μ[(∏ j,G j)|H] =ᵐ[μ] 0 :=
    (tensor_rows law ht hr hq stable mg bg (weak i) c).orthogonal hk hh ht compact
      (Finset.stronglyMeasurable_prod' _ (fun j _ => (mg j).mono (hr j))) (prod_bounded bg)
  choose C hc using bf
  have fi (i) := (integrable_const (C i)).mono'
    ((mf i).mono (hr i)).aestronglyMeasurable (hc i)
  let G (s : Finset I) (i : I) := if i ∈ s then μ[F i|Q i] else F i
  have gm (s i) : StronglyMeasurable[R i] (G s i) := by
    unfold G
    split
    · exact stronglyMeasurable_condExp.mono (qr i)
    · exact mf i
  have gb (s i) : ∃ c : ℝ, ∀ᵐ x ∂μ, ‖G s i x‖ ≤ c := by
    unfold G
    split
    · exact ⟨C i,ce_bound (hq i) (fi i) (hc i)⟩
    · exact ⟨_,hc i⟩
  have eq (s : Finset I) : μ[(∏ i,F i)|H] =ᵐ[μ] μ[(∏ i,G s i)|H] := by
    induction s using Finset.induction_on with
    | empty => simp [G]
    | @insert i s hi ih =>
      refine ih.trans (replace_one hr qr kill (gm s) (gm _) (gb s) (gb _) i ?_ ?_)
      · intro j hj
        simp [G,hj]
      · simp [G,hi]
  simpa only [G,mem_univ,if_true] using eq univ

end Relative

open Relative
variable {Ω I : Type} {K H P : MeasurableSpace Ω} {R Q : I → MeasurableSpace Ω}
  {m : MeasurableSpace Ω} {μ : Measure Ω} {T : ℕ → Ω → Ω}
  [Fintype I] [IsFiniteMeasure μ]

/-- Relative disjointness for tensors along the entire tower. -/
theorem Relative.Agreement.promote (law : Agreement μ K R Q)
    (ht : ∀ n, MeasurePreserving (T n) μ μ)
    (hr : ∀ i, R i ≤ m) (qr : ∀ i, Q i ≤ R i) (qh : ∀ i, Q i ≤ H)
    (stable : ∀ i n, @Measurable Ω Ω (R i) (R i) (T n))
    (weak : ∀ i, WeakOver μ T (R i) (Q i))
    (hb : K ≤ m) (tower : Tower μ T K H) :
    ProductLaw μ H R Q := by
  refine Agreement.to_product ?_ hr qh (tower.bounds hb).2
  clear qh
  induction tower with
  | base => exact law
  | step h _ hh compact ih =>
    exact lift_compact ih ht hr qr stable weak (h.bounds hb).2 hh compact
  | limit L _ ih =>
    intro F mf bf
    have all : ∀ᵐ x ∂μ, ∀ n, μ[(∏ i,F i)|L n] x = μ[(∏ i,μ[F i|Q i])|L n] x :=
      ae_all_iff.mpr fun n => ih n F mf bf
    filter_upwards [all,tendsto_ae_condExp (ℱ := L) (μ := μ) (∏ i,F i),
      tendsto_ae_condExp (ℱ := L) (μ := μ) (∏ i,μ[F i|Q i])] with x hx lim lim'
    exact tendsto_nhds_unique (lim.congr hx) lim'

/-- From the first line of (9) to the second with the relative structure
hypotheses exposed. -/
theorem ProductLaw.parameters (law : ProductLaw μ P R (fun _ => P))
    (ht : ∀ n, MeasurePreserving (T n) μ μ)
    (hp : P ≤ m) (hr : ∀ i, R i ≤ m) (pq : ∀ i, P ≤ Q i) (qr : ∀ i, Q i ≤ R i)
    (stable : ∀ i n, @Measurable Ω Ω (R i) (R i) (T n))
    (weak : ∀ i, WeakOver μ T (R i) (Q i))
    (qh : ∀ i,Q i ≤ H) (kp : K ≤ P) (tower : Tower μ T K H) :
    ProductLaw μ H R Q := by
  have base : Agreement μ K R Q := by
    intro F hf bf
    choose C hc using bf
    have hi (i) := (integrable_const (C i)).mono'
      ((hf i).mono (hr i)).aestronglyMeasurable (hc i)
    have hq (i) := (qr i).trans (hr i)
    have first := Agreement.of_product law kp hp
    let G (i) := μ[F i|Q i]
    have eq : (∏ i,μ[G i|P]) =ᵐ[μ] ∏ i,μ[F i|P] := by
      have each (i) : μ[G i|P] =ᵐ[μ] μ[F i|P] := condExp_condExp_of_le (pq i) (hq i)
      filter_upwards [ae_all_iff.mpr each] with x hx
      simp only [Finset.prod_apply,hx]
    have ag := first G (fun i => stronglyMeasurable_condExp.mono (qr i))
      (fun i => ⟨_,ce_bound (hq i) (hi i) (hc i)⟩)
    exact (first F hf (fun i => ⟨_,hc i⟩)).trans (ag.trans (condExp_congr_ae eq)).symm
  exact base.promote ht hr qr qh stable weak (kp.trans hp) tower

end Dynamics.JointRotation.Join.Saturation.Inverse
end

/-! # The second parameter law for actual ordered arrays

The assumptions concern only the lower level's mixing and the absolute
distal tower of the upper level, together with inclusions between the
specified fields. The law of the array, the plane marginals, the diagonal
invariance and all relative disjointness calculations are proved here or
in the imported modules. -/
open MeasureTheory Filter Topology TopologicalSpace ProbabilityTheory Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Ordered
open Saturation Saturation.Inverse Saturation.Inverse.Relative

section Family
variable {I A : Type} [Fintype I] [TopologicalSpace A] [MetrizableSpace A]
  [MeasurableSpace A] [BorelSpace A] [CompactSpace A]
  [MeasurableSpace (ProbabilityMeasure A)] [BorelSpace (ProbabilityMeasure A)]

theorem replicate_marginal (ν : Measure (ProbabilityMeasure A)) [IsProbabilityMeasure ν]
    (i : I) : MeasurePreserving (single i) (ν ⊗ₘ replicate I) (ν ⊗ₘ draw) := by
  have hm : Measurable (single (A := A) i) :=
    measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
  refine ⟨hm,?_⟩
  ext s hs
  rw [Measure.map_apply hm hs,Measure.compProd_apply (hm hs),Measure.compProd_apply hs]
  apply lintegral_congr
  intro θ
  let E := Prod.mk θ ⁻¹' s
  change Measure.pi (fun _ : I => (θ : Measure A)) (Function.eval i ⁻¹' E) = (θ : Measure A) E
  rw [← Set.univ_pi_update_univ,Measure.pi_pi,prod_eq_single i]
  · simp
  · intro j _ hj
    simp [Function.update_of_ne hj]
  · simp
end Family

variable {ι X K : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X}
  [IsProbabilityMeasure μ] {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ}
  [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K] [CompactSpace K]
  [MetrizableSpace K] [SecondCountableTopology K] {code : X → K}
  {u : Ultrafilter ℕ} {s : Finset (Slots ι)} {d : ℕ}

attribute [local instance high] labelMeas labelBorel labelCompact labelMetric

variable {hu : ∀ i, Pres μ (U i)} {hc : Measurable code}
    {σ : Measure (Label ι K (d+1))} {τ : Measure (Label ι K d)}

def plane (j₀ j : Slots ι) : State ι K (d+1) → State ι K d :=
  Prod.map (drop j₀) (read j)

def timeOn (S : ℕ → K → K) (n : ℕ) : State ι K d → State ι K d :=
  Prod.map id (diagonal (S n))

theorem Dist.plane_pres (hσ : Dist hu hc ρ u σ) (hτ : Dist hu hc ρ u τ)
    (hs : Minimal μ U ρ u s) {t : Finset (Slots ι)} (ht : t ⊂ s)
    (j₀ : Slots ι) (j : t) :
    MeasurePreserving (plane j₀ j.val) (initial σ) (initial τ) := by
  haveI := hτ.1
  exact (replicate_marginal τ j).comp (hσ.proper_law hτ hs ht j₀)

abbrev stateField (d : ℕ) :
    MeasurableSpace (State ι K d) := inferInstance

set_option maxHeartbeats 800000 in
theorem Dist.initial_parameters (hσ : Dist hu hc ρ u σ) (hτ : Dist hu hc ρ u τ)
    (hs : Minimal μ U ρ u s) {t : Finset (Slots ι)} (ht : t ⊂ s)
    (j₀ : Slots ι) (co : ∀ i j, Commute (U i) (U j))
    (i : ι) (S : ℕ → K → K) (ct : ∀ n, Continuous (S n))
    (eq : ∀ (n : ℕ) x, code ((U i ^ (n:ℤ)) x) = S n (code x))
    {Q : MeasurableSpace (State ι K d)} {H : MeasurableSpace (State ι K (d+1))}
    (gq : globals _ _ ≤ Q) (hq : Q ≤ stateField (ι := ι) (K := K) d)
    (qh : ∀ j : t, Q.comap (plane j₀ j.val) ≤ H)
    (weak : WeakOver (initial τ) (timeOn S) (stateField (ι := ι) (K := K) d) Q)
    (tower : Tower (initial σ) (timeOn S) ⊥ H) :
    ProductLaw (initial σ) H
      (fun j : t => MeasurableSpace.comap (plane j₀ j.val)
        (stateField (ι := ι) (K := K) d))
      (fun j : t => Q.comap (plane j₀ j.val)) := by
  letI := stateField (ι := ι) (K := K) d
  letI := stateField (ι := ι) (K := K) (d+1)
  haveI := hσ.1
  haveI := hτ.1
  have lo (n) : MeasurePreserving (timeOn S n) (initial τ) (initial τ) :=
    hτ.invariant co i n (S n) (ct n) (eq n)
  have up (n) : MeasurePreserving (timeOn S n) (initial σ) (initial σ) :=
    hσ.invariant co i n (S n) (ct n) (eq n)
  have pm (j : t) := hσ.plane_pres hτ hs ht j₀ j
  have equiv (j : t) (n : ℕ) : (plane (K := K) (d := d) j₀ j.val) ∘ timeOn S n =
      timeOn S n ∘ plane j₀ j.val := rfl
  have law := hσ.proper_product hτ hs ht j₀
  simp only [singleField,MeasurableSpace.comap_comp] at law
  refine law.parameters up ?_ (fun j => (pm j).measurable.comap_le)
    (fun j => ?_) (fun j => MeasurableSpace.comap_mono hq)
    (fun j => stable_comap (fun n => (lo n).measurable) (equiv j))
    (fun j => weak.pull hq (pm j) lo (equiv j)) qh bot_le tower
  · exact (MeasurableSpace.comap_mono globals_le).trans
      (hσ.proper_law hτ hs ht j₀).measurable.comap_le
  · have gx := MeasurableSpace.comap_mono (g := plane j₀ j.val) gq
    simp only [globals,MeasurableSpace.comap_comp] at gx ⊢
    exact gx

end Dynamics.JointRotation.Join.Ordered
end
