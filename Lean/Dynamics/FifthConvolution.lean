import Dynamics.FifthKernel
import Dynamics.FifthOrbit

/-! # Integral kernels approximated by rectangles

No independence of the two coordinates is used in the density argument.
The measure can in particular be a relative square singular to the
ordinary product measure. -/
open MeasureTheory Filter Topology Set
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Saturation.Inverse.Relative

set_option maxHeartbeats 850000
set_option synthInstance.maxSize 1024
variable {Ω : Type} {Q : MeasurableSpace Ω} [m : MeasurableSpace Ω] {ν : Measure (Ω × Ω)}
    [IsFiniteMeasure ν]

theorem tensor_induction (P : ((Ω × Ω) → ℝ) → Prop)
    (box : ∀ (A B : Set Ω), MeasurableSet A → MeasurableSet B → ∀ c : ℝ,
      P ((A ×ˢ B).indicator fun _ => c))
    (add : ∀ {u v}, Integrable u ν → Integrable v ν → P u → P v → P (u+v))
    (lim : ∀ {u}, Integrable u ν → (∀ ε : ℝ, 0 < ε → ∃ v,
      Integrable v ν ∧ P v ∧ (∫ z, ‖u z - v z‖ ∂ν) ≤ ε) → P u)
    {u : (Ω × Ω) → ℝ} (hu : Integrable u ν) : P u := by
  refine Integrable.induction P ?_ (fun _ _ _ => add) ?_ ?_ hu
  · intro c s hs _
    suffices ∀ t : Set (Ω × Ω), MeasurableSet t → ∀ d : ℝ, P (t.indicator fun _ => d) from
      this _ hs c
    refine MeasurableSpace.induction_on_inter (C := fun t _ =>
      ∀ d : ℝ, P (t.indicator fun _ => d)) generateFrom_prod.symm isPiSystem_prod ?_ ?_ ?_ ?_
    · intro d
      simpa using box ∅ univ MeasurableSet.empty MeasurableSet.univ d
    · rintro _ ⟨a,ha,b,hb,rfl⟩
      exact box a b ha hb
    · intro t ht ih d
      have aux : P (fun _ => d) := by
        simpa using box univ univ MeasurableSet.univ MeasurableSet.univ d
      have e : tᶜ.indicator (fun _ => d) = (fun _ => d) + t.indicator (fun _ => -d) := by
        funext x
        by_cases h : x ∈ t <;> simp [h]
      rw [e]
      exact add (integrable_const _) ((integrable_const _).indicator ht) aux (ih _)
    · intro f hdis hf ih d
      let U (n : ℕ) := ⋃ j < n, f j
      have hU (n : ℕ) : MeasurableSet (U n) :=
        MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => hf j
      have hu (n : ℕ) : P ((U n).indicator fun _ => d) := by
        induction n with
        | zero =>
          simpa [U] using box ∅ univ MeasurableSet.empty MeasurableSet.univ d
        | succ n hn =>
          have hd : Disjoint (U n) (f n) :=
            disjoint_iUnion_left.mpr fun j => disjoint_iUnion_left.mpr fun hj => hdis (ne_of_lt hj)
          have eq : U (n+1) = U n ∪ f n := by
            ext x
            simp only [U,mem_iUnion,mem_union]
            exact ⟨fun ⟨j,hj,hx⟩ => (lt_or_eq_of_le (Nat.le_of_lt_succ hj)).elim
              (fun hj => Or.inl ⟨j,hj,hx⟩) (fun eq => Or.inr (eq ▸ hx)),
              fun h => h.elim (fun ⟨j,hj,hx⟩ => ⟨j,Nat.lt_succ_of_lt hj,hx⟩)
                (fun hx => ⟨n,Nat.lt_succ_self n,hx⟩)⟩
          rw [eq,indicator_union_of_disjoint hd]
          exact add ((integrable_const _).indicator (hU n))
            ((integrable_const _).indicator (hf n)) hn (ih n d)
      refine lim ((integrable_const d).indicator (.iUnion hf)) fun ε hε => ?_
      let D (n : ℕ) (x : Ω × Ω) :=
        ‖(⋃ j, f j).indicator (fun _ => d) x - (U n).indicator (fun _ => d) x‖
      have ht : Tendsto (fun n => ∫ x, D n x ∂ν) atTop (𝓝 0) := by
        rw [← integral_zero (μ := ν) (G := ℝ)]
        refine tendsto_integral_of_dominated_convergence (fun _ => ‖d‖)
          (fun n => (((measurable_const.indicator (.iUnion hf)).sub
            (measurable_const.indicator (hU n))).norm).aestronglyMeasurable)
          (integrable_const _) ?_ ?_
        · intro n
          refine ae_of_all _ fun x => ?_
          by_cases hs : x ∈ ⋃ j, f j <;> by_cases hx : x ∈ U n <;> simp [D,hs,hx]
        · refine ae_of_all _ fun x => tendsto_const_nhds.congr' ?_
          by_cases hx : x ∈ ⋃ j, f j
          · obtain ⟨j,hj⟩ := mem_iUnion.mp hx
            filter_upwards [eventually_gt_atTop j] with n hn
            have hn' : x ∈ U n := mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨hn,hj⟩⟩
            simp [D,hx,hn']
          · refine Eventually.of_forall fun n => ?_
            have hn' : x ∉ U n := fun h => by
              obtain ⟨j,hj⟩ := mem_iUnion.mp h
              exact hx (mem_iUnion.mpr ⟨j,(mem_iUnion.mp hj).choose_spec⟩)
            simp [D,hx,hn']
      obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds hε)).exists
      exact ⟨_,(integrable_const _).indicator (hU n),hu n,hn.le⟩
  · apply isClosed_of_closure_subset
    intro g hg
    refine lim (L1.integrable_coeFn g) fun ε hε => ?_
    obtain ⟨f,hf,e⟩ := Metric.mem_closure_iff.mp hg ε hε
    refine ⟨f,L1.integrable_coeFn f,hf,?_⟩
    rw [dist_eq_norm,L1.norm_eq_integral_norm] at e
    refine le_trans (le_of_eq (integral_congr_ae ?_)) e.le
    filter_upwards [Lp.coeFn_sub g f] with x hx
    rw [hx]
    rfl
  · intro f g e hf h
    refine lim (hf.congr e) fun ε hε => ⟨_,hf,h,?_⟩
    exact (integral_eq_zero_of_ae (e.mono fun _ hx => by simp [hx])).le.trans hε.le

variable {μ : Measure Ω} {h g : Ω × Ω → ℝ}

/-- Conditional expectation as a function on the first state. -/
def regFst (ν : Measure (Ω × Ω)) (h : Ω × Ω → ℝ) : Ω → ℝ :=
  (StronglyMeasurable.exists_eq_measurable_comp (mY := m) (f := Prod.fst)
    (stronglyMeasurable_condExp (f := h) (μ := ν) (m := m.comap Prod.fst))).choose

omit [IsFiniteMeasure ν] in
theorem measurable_regFst : Measurable (regFst ν h) :=
  (StronglyMeasurable.exists_eq_measurable_comp (mY := m) (f := Prod.fst)
    (stronglyMeasurable_condExp (f := h) (μ := ν) (m := m.comap Prod.fst))).choose_spec.1.measurable

omit [IsFiniteMeasure ν] in
theorem regFst_eq : ν[h|m.comap Prod.fst] = regFst ν h ∘ Prod.fst :=
  (StronglyMeasurable.exists_eq_measurable_comp (mY := m) (f := Prod.fst)
    (stronglyMeasurable_condExp (f := h) (μ := ν) (m := m.comap Prod.fst))).choose_spec.2

omit [IsFiniteMeasure ν] in
theorem integrable_regFst (hfst : MeasurePreserving Prod.fst ν μ) : Integrable (regFst ν h) μ := by
  rw [← hfst.integrable_comp measurable_regFst.aestronglyMeasurable,← regFst_eq]
  exact integrable_condExp

theorem integral_regFst_mul (hfst : MeasurePreserving Prod.fst ν μ)
    (ih : Integrable h ν) {w : Ω → ℝ} (mw : Measurable w)
    (iw : Integrable (fun z => h z * w z.1) ν) :
    (∫ x, regFst ν h x * w x ∂μ) = ∫ z, h z * w z.1 ∂ν := by
  have hf : StronglyMeasurable[m.comap (@Prod.fst Ω Ω)] (w ∘ Prod.fst) :=
    mw.stronglyMeasurable.comp_measurable (Measurable.of_comap_le le_rfl)
  have eq := condExp_mul_of_stronglyMeasurable_right hf iw ih
  rw [regFst_eq (h := h)] at eq
  rw [← hfst.map_eq,integral_map hfst.measurable.aemeasurable
    (measurable_regFst.mul mw).aestronglyMeasurable]
  exact (integral_congr_ae eq.symm).trans (integral_condExp hfst.measurable.comap_le)

omit [IsFiniteMeasure ν] in
private theorem fst_eq (hfst : MeasurePreserving Prod.fst ν μ)
    {u v : Ω → ℝ} (mu : Measurable u) (mv : Measurable v)
    (e : (u ∘ Prod.fst) =ᵐ[ν] (v ∘ Prod.fst)) : u =ᵐ[μ] v := by
  change ∀ᵐ x ∂μ, u x = v x
  rw [← hfst.map_eq,ae_map_iff hfst.measurable.aemeasurable (measurableSet_eq_fun mu mv)]
  exact e

omit [IsFiniteMeasure ν] in
theorem regFst_add (hfst : MeasurePreserving Prod.fst ν μ)
    (ih : Integrable h ν) (ig : Integrable g ν) :
    regFst ν (h+g) =ᵐ[μ] regFst ν h + regFst ν g := by
  apply fst_eq hfst measurable_regFst (measurable_regFst.add measurable_regFst)
  have eq := condExp_add ih ig (m.comap Prod.fst)
  rw [regFst_eq,regFst_eq,regFst_eq] at eq
  exact eq

private theorem ce_norm (_hq : Q ≤ m) {u : Ω → ℝ} (iu : Integrable u μ) :
    ∀ᵐ x ∂μ, ‖μ[u|Q] x‖ ≤ μ[fun y => ‖u y‖ | Q] x := by
  have lo := condExp_mono (m := Q) iu.neg iu.norm (ae_of_all _ fun x =>
    show -(u x) ≤ ‖u x‖ from neg_le_abs _)
  have hi := condExp_mono (m := Q) iu iu.norm (ae_of_all _ fun x =>
    show u x ≤ ‖u x‖ from le_abs_self _)
  filter_upwards [lo,hi,condExp_neg (μ := μ) u Q] with x l r e
  rw [e] at l
  rw [Real.norm_eq_abs,abs_le]
  rw [Pi.neg_apply] at l
  exact ⟨by linarith,r⟩

theorem regFst_contract (hfst : MeasurePreserving Prod.fst ν μ)
    (ih : Integrable h ν) (ig : Integrable g ν) :
    (∫ x, ‖regFst ν h x - regFst ν g x‖ ∂μ) ≤ ∫ z, ‖h z - g z‖ ∂ν := by
  have hm := hfst.measurable.comap_le
  rw [← hfst.map_eq,integral_map hfst.measurable.aemeasurable
    (measurable_regFst.sub measurable_regFst).norm.aestronglyMeasurable]
  have e := condExp_sub ih ig (m.comap Prod.fst)
  rw [regFst_eq (h := h),regFst_eq (h := g)] at e
  have eq : (fun z => ‖regFst ν h z.1 - regFst ν g z.1‖) =ᵐ[ν]
      fun z => ‖ν[h-g|m.comap Prod.fst] z‖ := e.symm.mono fun _ hx => congrArg norm hx
  rw [integral_congr_ae eq]
  exact (integral_mono_ae integrable_condExp.norm integrable_condExp
    (ce_norm hm (ih.sub ig))).trans (integral_condExp hm).le

private theorem approx_ae {u v : ℕ → Ω → ℝ} (hu : Approx μ Q u)
    (e : ∀ n, u n =ᵐ[μ] v n) : Approx μ Q v := by
  intro ε hε
  obtain ⟨d,w,a,mw,iw,ma,h⟩ := hu ε hε
  refine ⟨d,w,a,mw,iw,ma,fun n => ?_⟩
  exact le_trans (le_of_eq (integral_congr_ae ((e n).symm.mono
    fun x hx => by dsimp only; rw [hx]))) (h n)

omit [IsFiniteMeasure ν] in
private theorem mul_int (hsnd : MeasurePreserving Prod.snd ν μ)
    (ih : Integrable h ν) {f : Ω → ℝ} (mf : Measurable f) {C : ℝ}
    (bf : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) :
    Integrable (fun z => h z * f z.2) ν := by
  have aux := ih.bdd_mul' (mf.comp measurable_snd).aestronglyMeasurable
    (hsnd.quasiMeasurePreserving.ae bf)
  simpa only [Function.comp_apply,mul_comm] using aux

variable [StandardBorelSpace Ω] [IsProbabilityMeasure μ]

theorem regFst_tensor (hQ : Q ≤ m) {w f : Ω → ℝ}
    (mw : Measurable w) {C : ℝ} (bw : ∀ x, ‖w x‖ ≤ C) (if' : Integrable f μ) :
    regFst (square μ Q) (fun z => w z.1 * f z.2) =ᵐ[μ] fun x => w x * μ[f|Q] x := by
  have i : Integrable (f ∘ Prod.snd) (square μ Q) :=
    ((square_snd hQ).integrable_comp if'.1).mpr if'
  have ih : Integrable (fun z => w z.1 * f z.2) (square μ Q) :=
    i.bdd_mul (mw.comp measurable_fst).aestronglyMeasurable ⟨C,fun z => bw z.1⟩
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ (integrable_regFst (square_fst hQ))
    (integrable_condExp.bdd_mul mw.aestronglyMeasurable ⟨C,bw⟩) ?_
  intro s hs _
  have aux : Integrable (fun z => (s.indicator w) z.1 * f z.2) (square μ Q) := by
    convert ih.indicator (measurable_fst hs) using 1
    funext z
    by_cases hx : z.1 ∈ s <;> simp [hx]
  have eq := square_mixed (f := s.indicator w) hQ if' aux
  have lhs : (∫ z, (s.indicator w) z.1 * f z.2 ∂square μ Q) =
      ∫ z in Prod.fst ⁻¹' s, w z.1 * f z.2 ∂square μ Q := by
    rw [← integral_indicator (measurable_fst hs)]
    apply integral_congr_ae
    filter_upwards with z
    by_cases hx : z.1 ∈ s <;> simp [hx]
  have rhs : (∫ x, s.indicator w x * μ[f|Q] x ∂μ) = ∫ x in s, w x * μ[f|Q] x ∂μ := by
    rw [← integral_indicator hs]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ s <;> simp [hx]
  rw [lhs,rhs] at eq
  refine Eq.trans ?_ eq
  have hf := square_fst (μ := μ) hQ
  have e := setIntegral_condExp hf.measurable.comap_le ih
    (show MeasurableSet[m.comap Prod.fst] (Prod.fst ⁻¹' s) from ⟨_,hs,rfl⟩)
  rw [regFst_eq] at e
  exact (show (∫ x in s, regFst (square μ Q) (fun z => w z.1 * f z.2) x ∂μ) =
    (∫ z in Prod.fst ⁻¹' s, (regFst (square μ Q) (fun z => w z.1 * f z.2) ∘ Prod.fst) z
      ∂square μ Q) from by
      have ee := setIntegral_map (μ := square μ Q) hs
        (measurable_regFst (ν := square μ Q)
          (h := fun z => w z.1 * f z.2)).aestronglyMeasurable hf.measurable.aemeasurable
      rw [hf.map_eq] at ee
      exact ee).trans e

theorem regFst_rotate (hQ : Q ≤ m) (T : Ω ≃ᵐ Ω)
    (ht : MeasurePreserving (Prod.map T T) (square μ Q) (square μ Q))
    (ih : Integrable h (square μ Q)) :
    regFst (square μ Q) h ∘ T =ᵐ[μ] regFst (square μ Q) (h ∘ Prod.map T T) := by
  let U := T.prodCongr T
  have hm : Measurable[m.comap Prod.fst,m.comap Prod.fst] U := by
    rintro _ ⟨s,hs,rfl⟩
    exact ⟨T ⁻¹' s,T.measurable hs,rfl⟩
  have hm' : Measurable[m.comap Prod.fst,m.comap Prod.fst] U.symm := by
    rintro _ ⟨s,hs,rfl⟩
    exact ⟨T.symm ⁻¹' s,T.symm.measurable hs,rfl⟩
  have eq := cond_rotate (square_fst (μ := μ) hQ).measurable.comap_le U ht hm hm' ih
  rw [regFst_eq,regFst_eq] at eq
  exact fst_eq (square_fst hQ) (measurable_regFst.comp T.measurable) measurable_regFst eq

/-- All uniformly bounded inputs lead to a relatively compact family.
The kernel only needs to be integrable, with no pointwise bound. -/
theorem convolution_compact (hQ : Q ≤ m) {f : ℕ → Ω → ℝ} (mf : ∀ n, Measurable (f n))
    {C : ℝ} (bf : ∀ n, ∀ᵐ x ∂μ, ‖f n x‖ ≤ C)
    (ih : Integrable h (square μ Q)) :
    Approx μ Q (fun n => regFst (square μ Q) (fun z => h z * f n z.2)) := by
  let ν := square μ Q
  have hf := square_fst (μ := μ) hQ
  have hs := square_snd (μ := μ) hQ
  let M (u : Ω × Ω → ℝ) (n : ℕ) (z : Ω × Ω) := u z * f n z.2
  let R (u : Ω × Ω → ℝ) (n : ℕ) := regFst ν (M u n)
  have im {u} (iu : Integrable u ν) (n : ℕ) : Integrable (M u n) ν :=
    mul_int hs iu (mf n) (bf n)
  have ir (u) (n) : Integrable (R u n) μ := integrable_regFst hf
  obtain ⟨x,hx⟩ := (bf 0).exists
  have hc := (norm_nonneg _).trans hx
  refine tensor_induction (ν := ν) (fun u => Approx μ Q (R u)) ?_ ?_ ?_ ih
  · intro A B hA hB c
    let w := A.indicator (fun _ => c)
    let g (n) := B.indicator (f n)
    have bw (x : Ω) : ‖w x‖ ≤ ‖c‖ := by by_cases hx : x ∈ A <;> simp [w,hx]
    have ig (n) : Integrable (g n) μ :=
      ((integrable_const C).mono' (mf n).aestronglyMeasurable (bf n)).indicator hB
    have bg (n) : ∀ᵐ x ∂μ, ‖μ[g n|Q] x‖ ≤ C := by
      have hb : (fun x => ‖g n x‖) ≤ᵐ[μ] fun _ => C := by
        filter_upwards [bf n] with x hx
        by_cases hy : x ∈ B
        · simpa only [g,Set.indicator_of_mem hy] using hx
        · simp [g,hy,hc]
      have H := condExp_mono (m := Q) (ig n).norm (integrable_const C) hb
      rw [condExp_const hQ] at H
      exact (ce_norm hQ (ig n)).and H |>.mono fun _ h => h.1.trans h.2
    have hw : Measurable w := measurable_const.indicator hA
    have iw : Integrable w μ := (integrable_const c).indicator hA
    refine approx_ae (Approx.weight hQ hw iw (fun _ => stronglyMeasurable_condExp.measurable) bg)
      fun n => ?_
    have eq : M ((A ×ˢ B).indicator (fun _ => c)) n = fun z => w z.1 * g n z.2 := by
      funext z
      by_cases hx : z.1 ∈ A <;> by_cases hy : z.2 ∈ B <;> simp [M,w,g,hx,hy]
    unfold R
    rw [eq]
    exact (regFst_tensor hQ hw bw (ig n)).symm
  · intro u v iu iv au av
    refine approx_ae (au.add av hQ (ir u) (ir v)) fun n => ?_
    have eq : M (u+v) n = M u n + M v n := by
      funext z
      simp [M,add_mul]
    change R u n + R v n =ᵐ[μ] R (u+v) n
    unfold R
    rw [eq]
    exact (regFst_add hf (im iu n) (im iv n)).symm
  · intro u iu lim
    refine Approx.limit hQ (ir u) fun ε hε => ?_
    have cp : 0 < C+1 := by linarith
    obtain ⟨v,iv,av,hv⟩ := lim (ε/(C+1)) (div_pos hε cp)
    refine ⟨R v,av,ir v,fun n => ?_⟩
    refine (regFst_contract hf (im iu n) (im iv n)).trans ?_
    have i : Integrable (fun z => ‖u z - v z‖) ν := (iu.sub iv).norm
    refine (integral_mono_ae ((im iu n).sub (im iv n)).norm (i.mul_const (C+1)) ?_).trans ?_
    · filter_upwards [hs.quasiMeasurePreserving.ae (bf n)] with z hz
      change ‖u z * f n z.2 - v z * f n z.2‖ ≤ ‖u z - v z‖ * (C+1)
      rw [← sub_mul,norm_mul]
      exact mul_le_mul_of_nonneg_left (hz.trans (by linarith)) (norm_nonneg _)
    · rw [integral_mul_const]
      exact (le_div_iff₀ cp).mp hv

/-- The first-state convolution of a diagonally invariant kernel with a bounded
test has a relatively compact orbit. The times need not obey a composition law. -/
theorem square_compact (hQ : Q ≤ m) (T : ℕ → Ω ≃ᵐ Ω)
    (hT : ∀ n, MeasurePreserving (Prod.map (T n) (T n)) (square μ Q) (square μ Q))
    (ih : Integrable h (square μ Q))
    (inv : ∀ n, h ∘ Prod.map (T n) (T n) =ᵐ[square μ Q] h)
    {f : Ω → ℝ} (mf : Measurable f) {C : ℝ} (bf : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) :
    Approx μ Q (fun n => regFst (square μ Q) (fun z => h z * f z.2) ∘ T n) := by
  have hf := square_fst (μ := μ) hQ
  have ht (n) : MeasurePreserving (T n) μ μ := by
    refine ⟨(T n).measurable,?_⟩
    have e := Measure.map_map (T n).measurable hf.measurable (μ := square μ Q)
    rw [hf.map_eq] at e
    exact e.trans (hf.comp (hT n)).map_eq
  have bt (n) : ∀ᵐ x ∂μ, ‖(f ∘ T n) x‖ ≤ C := (ht n).quasiMeasurePreserving.ae bf
  refine approx_ae (convolution_compact hQ (fun n => mf.comp (T n).measurable) bt ih)
    fun n => ?_
  have e : (fun z => h z * (f ∘ T n) z.2) =ᵐ[square μ Q]
      (fun z => h z * f z.2) ∘ Prod.map (T n) (T n) := by
    filter_upwards [inv n] with z hz
    exact congrArg (fun r => r * f (T n z.2)) hz.symm
  refine EventuallyEq.trans ?_ (regFst_rotate hQ (T n) (hT n)
    (mul_int (square_snd hQ) ih mf bf)).symm
  apply fst_eq hf measurable_regFst measurable_regFst
  rw [← regFst_eq,← regFst_eq]
  exact condExp_congr_ae e

end Dynamics.JointRotation.Join.Saturation.Inverse.Relative
