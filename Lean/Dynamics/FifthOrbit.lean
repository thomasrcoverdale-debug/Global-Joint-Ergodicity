import Dynamics.NextDistalStep
/-! # Compact families over a factor
A finite menu of integrable functions can be used at each time, with
the selection made measurably over the lower field. -/
noncomputable section
open MeasureTheory Filter Topology Finset
open scoped Classical
namespace Dynamics.JointRotation.Join.Saturation.Inverse.Relative
variable {Ω : Type} {Q : MeasurableSpace Ω} {m : MeasurableSpace Ω}
  {μ : Measure Ω} {u v : ℕ → Ω → ℝ}

def Approx (μ : @Measure Ω m) (Q : MeasurableSpace Ω) (u : ℕ → Ω → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ d : ℕ, ∃ w : Fin d → Ω → ℝ, ∃ a : ℕ → Ω → Fin d,
    (∀ j, Measurable[m] (w j)) ∧ (∀ j, Integrable (w j) μ) ∧ (∀ n, Measurable[Q] (a n)) ∧
    ∀ n, (∫ x, ‖u n x - w (a n x) x‖ ∂μ) ≤ ε


theorem menu_int {d : ℕ} {a : Ω → Fin d} {w : Fin d → Ω → ℝ}
    (ha : Measurable a) (iw : ∀ j, Integrable (w j) μ) :
    Integrable (fun x => w (a x) x) μ := by
  have eq : (fun x => w (a x) x) =
      ∑ i, {x | a x = i}.indicator (w i) := by
    funext x
    simp [sum_apply, Set.indicator, eq_comm]
    rw [Finset.sum_eq_single (a x)]
    · simp
    · intro i _ hi; simp [hi]
    · simp
  rw [eq]
  exact integrable_finset_sum' _ fun i _ => (iw i).indicator (ha (measurableSet_singleton i))

theorem Approx.limit (hq : Q ≤ m) (iu : ∀ n, Integrable (u n) μ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ v, Approx μ Q v ∧ (∀ n, Integrable (v n) μ) ∧
      ∀ n, (∫ x, ‖u n x - v n x‖ ∂μ) ≤ ε) : Approx μ Q u := by
  intro ε he
  obtain ⟨v,hv,iv,e⟩ := h (ε/2) (half_pos he)
  obtain ⟨d,w,a,mw,iw,ma,e'⟩ := hv (ε/2) (half_pos he)
  refine ⟨d,w,a,mw,iw,ma,fun n => ?_⟩
  have it := menu_int ((ma n).mono hq le_rfl) iw
  refine (integral_mono ((iu n).sub it).norm
    (((iu n).sub (iv n)).norm.add ((iv n).sub it).norm)
    (fun x => norm_sub_le_norm_sub_add_norm_sub _ (v n x) _)).trans ?_
  rw [integral_add' ((iu n).sub (iv n)).norm ((iv n).sub it).norm]
  exact (add_le_add (e n) (e' n)).trans (le_of_eq (add_halves ε))

theorem Approx.binary (hu : Approx μ Q u) (hv : Approx μ Q v) (hq : Q ≤ m)
    (iu : ∀ n, Integrable (u n) μ) (iv : ∀ n, Integrable (v n) μ)
    (f : ℝ → ℝ → ℝ) (mf : Measurable (Function.uncurry f))
    (fi : ∀ {g h : Ω → ℝ}, Integrable g μ → Integrable h μ →
      Integrable (fun x => f (g x) (h x)) μ)
    (lf : ∀ a b c d, ‖f a b - f c d‖ ≤ ‖a - c‖ + ‖b - d‖) :
    Approx μ Q (fun n x => f (u n x) (v n x)) := by
  intro ε he
  obtain ⟨d,w,a,mw,iw,ma,e⟩ := hu (ε/2) (half_pos he)
  obtain ⟨k,t,b,mt,it,mb,e'⟩ := hv (ε/2) (half_pos he)
  let r := Fintype.equivFin (Fin d × Fin k)
  refine ⟨_,fun j x => f (w (r.symm j).1 x) (t (r.symm j).2 x),
    fun n x => r (a n x,b n x),fun j => mf.comp ((mw _).prodMk (mt _)),
    fun _ => fi (iw _) (it _), fun n => (measurable_of_countable r).comp
      ((ma n).prodMk (mb n)),fun n => ?_⟩
  simp only [Equiv.symm_apply_apply]
  have hw := menu_int ((ma n).mono hq le_rfl) iw
  have ht := menu_int ((mb n).mono hq le_rfl) it
  have i := ((iu n).sub hw).norm
  have j := ((iv n).sub ht).norm
  refine (integral_mono ((fi (iu n) (iv n)).sub (fi hw ht)).norm
    (i.add j) (fun x => lf _ _ _ _)).trans ?_
  rw [integral_add' i j]
  exact (add_le_add (e n) (e' n)).trans (le_of_eq (add_halves ε))

theorem Approx.add (hu : Approx μ Q u) (hv : Approx μ Q v) (hq : Q ≤ m)
    (iu : ∀ n, Integrable (u n) μ) (iv : ∀ n, Integrable (v n) μ) :
    Approx μ Q (u + v) :=
  hu.binary hv hq iu iv (· + ·) (measurable_fst.add measurable_snd)
    (fun {_ _} hg hh => hg.add hh) fun a b c d => by
      rw [add_sub_add_comm]
      exact norm_add_le _ _


private theorem quantize (C δ : ℝ) (hd : 0 < δ) :
    ∃ d : ℕ, ∃ b : Fin d → ℝ, ∃ a : ℝ → Fin d,
      Measurable a ∧ ∀ t, ‖t‖ ≤ C → ‖t - b (a t)‖ ≤ δ := by
  obtain ⟨s,_,hs,cov⟩ := Metric.finite_approx_of_totallyBounded
    (isCompact_Icc (a := -|C|) (b := |C|)).totallyBounded δ hd
  have cov' (t : ℝ) (ht : ‖t‖ ≤ C) : ∃ z : s, ‖t - z.val‖ < δ := by
    have hm := cov (show t ∈ Set.Icc (-|C|) |C| from
      abs_le.mp ((Real.norm_eq_abs t).symm.le.trans (ht.trans (le_abs_self _))))
    obtain ⟨z,hz,h⟩ := Set.mem_iUnion₂.mp hm
    exact ⟨⟨z,hz⟩,by simpa [Metric.mem_ball,dist_eq_norm] using h⟩
  letI := hs.fintype
  let e := Fintype.equivFin (Option s)
  letI : MeasurableSpace (Option s) := ⊤
  let b (i : Fin (Fintype.card (Option s))) := ((e.symm i).map Subtype.val).getD 0
  obtain ⟨g,hg⟩ := exists_surjective_nat (Fin (Fintype.card (Option s)))
  let p (t : ℝ) (n : ℕ) := C < ‖t‖ ∨ ‖t - b (g n)‖ < δ
  have hp (t : ℝ) : ∃ n, p t n := by
    by_cases h : ‖t‖ ≤ C
    · obtain ⟨z,hz⟩ := cov' t h
      obtain ⟨n,hn⟩ := hg (e (some z))
      exact ⟨n,Or.inr (by simpa [hn,b] using hz)⟩
    · exact ⟨0, Or.inl (not_le.mp h)⟩
  have hm (n) : MeasurableSet {t | p t n} :=
    (measurableSet_lt measurable_const measurable_id.norm).union
      (measurableSet_lt (measurable_id.sub measurable_const).norm measurable_const)
  exact ⟨_,b,fun t => g (Nat.find (hp t)),(measurable_of_countable g).comp
    (measurable_find hp hm),fun t ht => ((Nat.find_spec (hp t)).resolve_left (not_lt.mpr ht)).le⟩

theorem Approx.weight (_hq : Q ≤ m) {w : Ω → ℝ} (hw : Measurable w) (iw : Integrable w μ)
    (ha : ∀ n, Measurable[Q] (u n)) {C : ℝ} (ba : ∀ n, ∀ᵐ x ∂μ, ‖u n x‖ ≤ C) :
    Approx μ Q (fun n x => w x * u n x) := by
  intro ε he
  let L := ∫ x, ‖w x‖ ∂μ
  have hL : 0 ≤ L := integral_nonneg fun _ => norm_nonneg _
  let δ := ε / (L + 1)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨d,b,a,ma,ha'⟩ := quantize C δ hd
  refine ⟨d,fun j x => w x * b j,fun n x => a (u n x),fun _ => hw.mul measurable_const,
    fun _ => iw.mul_const _,fun n => ma.comp (ha n),fun n => ?_⟩
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
    (iw.norm.mul_const δ) ?_).trans ?_
  · filter_upwards [ba n] with x hx
    simp only [← mul_sub,norm_mul]
    exact mul_le_mul_of_nonneg_left (ha' _ hx) (norm_nonneg _)
  · rw [integral_mul_const]
    change L * δ ≤ ε
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hd.le).trans
      (by rw [show δ = ε / (L + 1) from rfl, mul_div_cancel₀ _ (by positivity : L + 1 ≠ 0)])
end Dynamics.JointRotation.Join.Saturation.Inverse.Relative

