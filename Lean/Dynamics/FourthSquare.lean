import Dynamics.NextRegression
import Dynamics.NextProjection
import Dynamics.AdvanceSquareSelection
import Dynamics.ThirdFocus

/-!
# From suffix regression to a common set of good fibres

We disintegrate (S) over the full global label. Equality of the two kernels
of pairs gives one exceptional null set for all events. On every remaining
fibre the regression against a lifted slot factors through the original
coordinate as required in (T).
-/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical
noncomputable section

namespace Dynamics.JointRotation.Plane.Shared

set_option maxHeartbeats 650000

section Event
variable {Ω X Z Y : Type} {R : MeasurableSpace Ω} [m : MeasurableSpace Ω] [MeasurableSpace X]
  [MeasurableSpace Y] [MeasurableSpace Z] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {v : Ω → X} {s : Ω → Z} {y : Ω → Y}
  {k : Kernel Z X} [IsMarkovKernel k]

/-- Event-kernel and real conditional-expectation versions of a conditional law. -/
theorem given_iff_event_regression (hr : R ≤ m) (hv : Measurable v)
    (hs : Measurable[R] s) :
    Given μ R v s k ↔ ∀ t, MeasurableSet t →
      (fun w => (k (s w) t).toReal) =ᵐ[μ] μ[(v ⁻¹' t).indicator (fun _ => (1:ℝ))|R] := by
  have hm (t : Set X) (ht : MeasurableSet t) : Measurable (fun w => k (s w) t) :=
    (k.measurable_coe ht).comp (hs.mono hr le_rfl)
  have val (t : Set X) (ht : MeasurableSet t) (a : Set Ω) :
      (∫ w in a, (k (s w) t).toReal ∂μ) = ∫ w in a, (v ⁻¹' t).indicator (fun _ => (1:ℝ)) w ∂μ ↔
      μ (a ∩ v ⁻¹' t) = ∫⁻ w in a, k (s w) t ∂μ := by
    rw [integral_toReal (hm t ht).aemeasurable (ae_of_all _ fun _ => measure_lt_top _ _),
      integral_indicator (hv ht), setIntegral_const, smul_eq_mul, mul_one,
      measureReal_def, Measure.restrict_apply (hv ht), inter_comm,
      ENNReal.toReal_eq_toReal _ (measure_ne_top _ _), eq_comm]
    exact ne_of_lt ((lintegral_mono (g := fun _ => (1 : ENNReal))
      (fun _ => prob_le_one)).trans_lt (by simp [measure_lt_top]))
  constructor
  · intro h t ht
    have hi : Integrable (fun w => (k (s w) t).toReal) μ := by
      refine (integrable_const (1:ℝ)).mono' (hm t ht).ennreal_toReal.aestronglyMeasurable ?_
      filter_upwards with w
      rw [Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg]
      exact (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one).trans_eq ENNReal.toReal_one
    exact ae_eq_condExp_of_forall_setIntegral_eq hr ((integrable_const _).indicator (hv ht))
      (fun _ _ _ => hi.integrableOn) (fun a ha _ => (val t ht a).mpr (h.2 a ha t ht))
      (((k.measurable_coe ht).comp hs).ennreal_toReal.aestronglyMeasurable)
  · intro h
    refine ⟨hs,fun a ha t ht => (val t ht a).mp ?_⟩
    rw [integral_congr_ae (ae_restrict_of_ae (h t ht)),
      setIntegral_condExp hr ((integrable_const _).indicator (hv ht)) ha]

theorem Given.stable (h : Given μ R v s k) (hr : R ≤ m) (hv : Measurable v) :
    Stable μ (MeasurableSpace.comap v inferInstance) R (MeasurableSpace.comap s inferInstance) := by
  have hs : Measurable[MeasurableSpace.comap s inferInstance] s := Measurable.of_comap_le le_rfl
  rintro _ ⟨t,ht,rfl⟩
  exact ((given_iff_event_regression hr hv h.1).mp h t ht).symm.trans
    ((given_iff_event_regression (h.1.comap_le.trans hr) hv hs).mp
      (h.shrink h.1.comap_le hs) t ht)

omit [IsProbabilityMeasure μ] in
theorem given_of_pair (hy : Measurable y) (hv : Measurable v)
    {e : Y → Z} (he : Measurable e) [IsFiniteMeasure μ]
    (law : μ.map (fun w => (y w,v w)) = μ.map y ⊗ₘ k.comap e he) :
    Given μ (MeasurableSpace.comap y inferInstance) v (e ∘ y) k := by
  refine ⟨he.comp (Measurable.of_comap_le le_rfl),?_⟩
  rintro _ ⟨d,hd,rfl⟩ t ht
  have h := congrArg (fun p : Measure (Y × X) => p (d ×ˢ t)) law
  dsimp only at h
  rw [Measure.map_apply (hy.prodMk hv) (hd.prod ht), Measure.compProd_apply_prod hd ht,
    setLIntegral_map hd ((k.comap e he).measurable_coe ht) hy] at h
  exact h

/-- The conditional kernel over the smaller observation also works for the larger one. -/
theorem Stable.given [StandardBorelSpace X] [Nonempty X]
    (hr : R ≤ m) (hv : Measurable v) (hs : Measurable[R] s)
    (h : Stable μ (MeasurableSpace.comap v inferInstance) R (MeasurableSpace.comap s inferInstance)) :
    Given μ R v s (μ.map fun w => (s w,v w)).condKernel := by
  let ν := μ.map fun w => (s w,v w)
  have hm := hs.mono hr le_rfl
  have hf : ν.fst = μ.map s := Measure.map_map measurable_fst (hm.prodMk hv)
  have law : ν = μ.map s ⊗ₘ ν.condKernel.comap id measurable_id := by
    have eq : ν.condKernel.comap id measurable_id = ν.condKernel := by ext1; rfl
    rw [eq,← hf,Measure.disintegrate]
  have base : Given μ (MeasurableSpace.comap s inferInstance) v s ν.condKernel :=
    given_of_pair hm hv measurable_id law
  apply (given_iff_event_regression hr hv hs).mpr
  intro t ht
  exact ((given_iff_event_regression hm.comap_le hv base.1).mp base t ht).trans
    (h _ ⟨t,ht,rfl⟩).symm

end Event

section Fibres
variable {B A W X Y Z : Type} [MeasurableSpace B] [MeasurableSpace A]
  [MeasurableSpace W] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  {ρ : Measure B} [IsProbabilityMeasure ρ] {κ : Kernel B A} [IsMarkovKernel κ]

private theorem labelled_map {g : A → W} (hg : Measurable g) :
    (ρ ⊗ₘ κ).map (Prod.map id g) = ρ ⊗ₘ κ.map g := by
  haveI := Kernel.IsMarkovKernel.map κ hg
  ext s hs
  have hm : Measurable (Prod.map (id : B → B) g) := measurable_id.prodMap hg
  rw [Measure.map_apply hm hs,Measure.compProd_apply (hm hs),Measure.compProd_apply hs]
  exact lintegral_congr fun b => (Kernel.map_apply' κ hg b (measurable_prodMk_left hs)).symm

private theorem reassociate (l : Kernel (B × A) X) [IsMarkovKernel l] :
    ((ρ ⊗ₘ κ) ⊗ₘ l).map (fun z => (z.1.1,z.1.2,z.2)) = ρ ⊗ₘ (κ ⊗ₖ l) := by
  have hm : Measurable (fun z : (B × A) × X => (z.1.1,z.1.2,z.2)) :=
    measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)
  ext s hs
  rw [Measure.map_apply hm hs,Measure.compProd_apply (hm hs),
    Measure.lintegral_compProd (Kernel.measurable_kernel_prodMk_left (hm hs)),
    Measure.compProd_apply hs]
  exact lintegral_congr fun b => (Kernel.compProd_apply (measurable_prodMk_left hs) κ l b).symm

/-- Fibrewise regression on a measurable regrouping of the sampled states.
The only stability hypothesis is on the integrated law, with the global
label retained in both conditioning fields. -/
theorem Stable.fibres [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Y]
    {g : A → W} {y : W → Y} {v : W → X} {e : Y → Z}
    (hg : Measurable g) (hy : Measurable y) (hv : Measurable v) (he : Measurable e)
    (h : Stable (ρ ⊗ₘ κ) (MeasurableSpace.comap (v ∘ g ∘ Prod.snd) inferInstance)
      (MeasurableSpace.comap (Prod.map id (y ∘ g)) inferInstance)
      (MeasurableSpace.comap (Prod.map id (e ∘ y ∘ g)) inferInstance)) :
    ∀ᵐ b ∂ρ, Stable ((κ b).map g) (MeasurableSpace.comap v inferInstance)
      (MeasurableSpace.comap y inferInstance) (MeasurableSpace.comap (e ∘ y) inferInstance) := by
  let p : B × A → B × Y := Prod.map id (y ∘ g)
  let q : B × A → X := v ∘ g ∘ Prod.snd
  let r : B × Y → B × Z := Prod.map id e
  have hp : Measurable p := measurable_id.prodMap (hy.comp hg)
  have hq : Measurable q := hv.comp (hg.comp measurable_snd)
  have hr : Measurable r := measurable_id.prodMap he
  let L := ((ρ ⊗ₘ κ).map (fun w => (r (p w),q w))).condKernel
  have hp' : Measurable[MeasurableSpace.comap p inferInstance] p := Measurable.of_comap_le le_rfl
  have given : Given (ρ ⊗ₘ κ) (MeasurableSpace.comap p inferInstance) q (r ∘ p) L :=
    h.given hp.comap_le hq (hr.comp hp')
  have pair := given.pair_map hp.comap_le hp' hq hr (ae_of_all _ fun _ => rfl)
  let f : W → Y × X := fun w => (y w,v w)
  have hf : Measurable f := hy.prodMk hv
  haveI := Kernel.IsMarkovKernel.map κ ((hy.comp hg))
  haveI := Kernel.IsMarkovKernel.map κ (hf.comp hg)
  let assoc := fun z : (B × Y) × X => (z.1.1,z.1.2,z.2)
  have ha : Measurable assoc := measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)
  have law : ρ ⊗ₘ κ.map (f ∘ g) = ρ ⊗ₘ (κ.map (y ∘ g) ⊗ₖ L.comap r hr) := by
    have hh := congrArg (Measure.map assoc) pair
    rw [Measure.map_map ha (hp.prodMk hq), show (ρ ⊗ₘ κ).map p = ρ ⊗ₘ κ.map (y ∘ g)
      from labelled_map (hy.comp hg)] at hh
    rw [← labelled_map (hf.comp hg),← reassociate]
    exact hh
  filter_upwards [Kernel.ae_eq_of_compProd_eq law] with b hb
  rw [Kernel.compProd_apply_eq_compProd_sectR,Kernel.map_apply κ (hf.comp hg),
    Kernel.map_apply κ (hy.comp hg),← Measure.map_map hf hg,← Measure.map_map hy hg] at hb
  letI := isProbabilityMeasure_map (μ := κ b) hg.aemeasurable
  have G : Given ((κ b).map g) (MeasurableSpace.comap y inferInstance) v (e ∘ y)
      (Kernel.sectR L b) := given_of_pair hy hv he hb
  exact G.stable hy.comap_le hv

end Fibres
end Dynamics.JointRotation.Plane.Shared

namespace Dynamics.JointRotation.Plane.Shared

/-- A bounded complex regression on a larger field implies stability on every
intermediate field, provided that the response uses only the smaller field. -/
theorem Stable.of_regression {Ω X : Type} {S O H : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    [MeasurableSpace X] {μ : Measure Ω} [IsProbabilityMeasure μ] {v : Ω → X}
    (hv : Measurable v) (hS : S ≤ O) (hO : O ≤ H) (hH : H ≤ m)
    (reg : ∀ F : X → ℂ, BM F → AEStronglyMeasurable[S] (μ[F ∘ v|H]) μ) :
    Stable μ (MeasurableSpace.comap v inferInstance) O S := by
  rintro _ ⟨t,ht,rfl⟩
  let f := (v ⁻¹' t).indicator (fun _ => (1:ℝ))
  let F := t.indicator (fun _ => (1:ℂ))
  have hi : Integrable f μ := (integrable_const _).indicator (hv ht)
  have hf : BM F := by
    refine ⟨measurable_const.indicator ht,1,zero_le_one,fun x => ?_⟩
    by_cases h : x ∈ t <;> simp [F,h]
  have cast : (fun x => ((μ[f|H]) x : ℂ)) =ᵐ[μ] μ[F ∘ v|H] := by
    have e : F ∘ v = (fun x => (f x : ℂ)) := by
      funext x
      by_cases hx : v x ∈ t <;> simp [F,f,hx]
    rw [e]
    have hc : Integrable (fun x => ((μ[f|H]) x : ℂ)) μ := integrable_condExp.ofReal
    refine ae_eq_condExp_of_forall_setIntegral_eq hH hi.ofReal (fun _ _ _ => hc.integrableOn)
      (fun a ha _ => ?_) (Complex.continuous_ofReal.comp_stronglyMeasurable
        stronglyMeasurable_condExp).aestronglyMeasurable
    rw [integral_complex_ofReal,integral_complex_ofReal,setIntegral_condExp hH hi ha]
  have hs : AEStronglyMeasurable[S] (μ[f|H]) μ :=
    Complex.continuous_re.comp_aestronglyMeasurable ((reg F hf).congr cast.symm)
  have step (R : MeasurableSpace Ω) (h : S ≤ R) (h' : R ≤ H) :
      μ[f|R] =ᵐ[μ] μ[f|H] :=
    (condExp_condExp_of_le h' hH).symm.trans
      (condExp_of_aestronglyMeasurable' (h'.trans hH) (hs.mono h) integrable_condExp)
  exact (step O hS hO).trans (step S le_rfl (hS.trans hO)).symm

end Dynamics.JointRotation.Plane.Shared

namespace Dynamics.JointRotation.Join
open Plane.Shared

set_option maxHeartbeats 750000
set_option synthInstance.maxSize 1024

/-- (S) at singletons suffices on an arbitrary extension. The variable
`g a` lists the lifted states of the sample and `x` reads an original entry.
The observation field may retain additional data beyond the label and slot. -/
theorem SlotEvents.of_regression {B A K Y I : Type} [Fintype I] [MeasurableSpace B]
    [MeasurableSpace A] [MeasurableSpace K] [MeasurableSpace Y]
    [StandardBorelSpace K] [StandardBorelSpace Y]
    {ρ : Measure B} [IsProbabilityMeasure ρ] {κ : Kernel B A} [IsMarkovKernel κ]
    {g : A → I → Y} {x : Y → K} (hg : Measurable g) (hx : Measurable x)
    (H : I → MeasurableSpace (B × A))
    (le : ∀ i, H i ≤ inferInstanceAs (MeasurableSpace (B × A)))
    (obs : ∀ i, Measurable[H i] (Prod.map id (fun a => g a i) : B × A → B × Y))
    (reg : ∀ i (F : (I → K) → ℂ), BM F →
      AEStronglyMeasurable[MeasurableSpace.comap
        (Prod.map id (fun a => x (g a i)) : B × A → B × K) inferInstance]
        ((ρ ⊗ₘ κ)[fun z => F (fun j => x (g z.2 j))|H i]) (ρ ⊗ₘ κ)) :
    ∀ᵐ b ∂ρ, SlotEvents ⟨(κ b).map g,isProbabilityMeasure_map hg.aemeasurable⟩ x := by
  let v : (I → Y) → I → K := fun z j => x (z j)
  have hv : Measurable v := measurable_pi_lambda _ fun j => hx.comp (measurable_pi_apply j)
  haveI : Nonempty (I → K) := (Measure.nonempty_of_neZero (ρ ⊗ₘ κ)).map (v ∘ g ∘ Prod.snd)
  apply ae_all_iff.mpr
  intro i
  refine Stable.fibres hg (measurable_pi_apply i) hv hx ?_
  apply Stable.of_regression (hv.comp (hg.comp measurable_snd)) _ (obs i).comap_le (le i) (reg i)
  have h : Measurable (Prod.map (id : B → B) x) := measurable_id.prodMap hx
  have hp : Measurable[MeasurableSpace.comap (Prod.map id (fun a => g a i) : B × A → B × Y) inferInstance] (Prod.map id (fun a => g a i) : B × A → B × Y) := Measurable.of_comap_le le_rfl
  exact (h.comp hp).comap_le

end Dynamics.JointRotation.Join

namespace Dynamics.JointRotation.Join.Ordered
open Regression TopologicalSpace

set_option maxHeartbeats 950000
set_option synthInstance.maxSize 1024
variable {ι X K I : Type} [Fintype ι] [Fintype I] [MeasurableSpace X] {μ : Measure X}
  [IsProbabilityMeasure μ] {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ}
  [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K] [CompactSpace K]
  [MetrizableSpace K] [SecondCountableTopology K] {code : X → K}
  {u : Ultrafilter ℕ} {m n : ℕ}

attribute [local instance high] labelMeas labelBorel labelCompact labelMetric

variable {hu : ∀ i, Pres μ (U i)} {hc : Measurable code}
    {σ : Measure (Label ι K (m+n))} {τ : Measure (Label ι K n)}

namespace Regression

/-- The state in each retained position is its whole prefix column. -/
def columns (m : ℕ) (j : I → Fin n → Slots ι) (a : Cube ι K (m+n)) : I → Cube ι K m :=
  fun i c => a (cat c n (j i))

omit [Fintype ι] [Fintype I] [TopologicalSpace K] [BorelSpace K] [CompactSpace K]
    [MetrizableSpace K] [SecondCountableTopology K] in
theorem columns_meas (m : ℕ) (j : I → Fin n → Slots ι) :
    Measurable (columns (K := K) m j) :=
  measurable_pi_lambda _ fun _ => measurable_pi_lambda _ fun _ => measurable_pi_apply _

def columnLaw (j : I → Fin n → Slots ι) (θ : Label ι K (m+n)) :
    ProbabilityMeasure (I → Cube ι K m) :=
  θ.map (columns_meas m j).aemeasurable

omit [Fintype ι] [Fintype I] [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K]
    [CompactSpace K] [MetrizableSpace K] [SecondCountableTopology K] in
theorem insert_prefix (c : Fin m → Slots ι) (w : Fin n → Slots ι) (d : Fin m → Slots ι) :
    (Mask.prefix m n).insert (cat c n w) d = cat d n w := by
  induction n with
  | zero =>
    suffices ∀ z d : Fin m → Slots ι, (Mask.prefix.all m).insert z d = d from this c d
    clear c d
    induction m with
    | zero => intro z d; exact funext fun i => Fin.elim0 i
    | succ m ih =>
      intro z d
      simp only [Mask.prefix.all,Mask.insert,ih,Fin.snoc_init_self]
  | succ n ih =>
    simp only [Mask.prefix,cat,Mask.insert,Fin.init_snoc,ih]
    erw [Fin.snoc_last]

end Regression

/-- Simultaneous (T), common lifted marginals, and the projected tuple law
for any retained subset of suffix words. No stability assumption on a
fibre, and no prior choice of a good label, is needed. -/
theorem Dist.slot_events (hσ : Dist hu hc ρ u σ) (hτ : Dist hu hc ρ u τ)
    (hl : ∀ k, Law (ρ k)) (co : ∀ i j, Commute (U i) (U j)) (T : Action U code)
    (z : Fin (m+n) → Slots ι) (j : I → Fin n → Slots ι) :
    ∀ᵐ θ ∂σ, Sides ((Mask.prefix m n).project z θ).toMeasure (columnLaw j θ) ∧
      ∀ c : Fin m → Slots ι,
        SlotEvents (columnLaw j θ) (fun y => y c) ∧
        MeasurePreserving (fun y i => y i c) (columnLaw j θ).toMeasure
          (((Mask.suffix m n).project z θ).toMeasure.map (fun a i => a (j i))) := by
  letI : MetricSpace K := metrizableSpaceMetric K
  haveI := hσ.1
  have sel : Measurable (fun a : Cube ι K n => fun i => a (j i)) :=
    measurable_pi_lambda _ fun _ => measurable_pi_apply _
  have stable (c : Fin m → Slots ι) : ∀ᵐ θ ∂σ, SlotEvents (columnLaw j θ) (fun y => y c) := by
    let H := fun i => MeasurableSpace.comap (Regression.observed (K := K) m {j i}) inferInstance
    refine SlotEvents.of_regression (ρ := σ) (κ := draw) (columns_meas m j) (measurable_pi_apply c)
      H (fun i => (observed_cont m {j i}).measurable.comap_le) ?_ ?_
    · intro i
      let pick := fun b : Label ι K (m+n) × ((Fin m → Slots ι) → ({j i} : Set _) → K) =>
        (b.1, fun d => b.2 d ⟨j i,mem_singleton _⟩)
      have mp : Measurable pick := measurable_fst.prodMk (measurable_pi_lambda _ fun d =>
        (measurable_pi_apply _).comp ((measurable_pi_apply d).comp measurable_snd))
      have ob : Measurable[H i] (Regression.observed (K := K) m {j i}) :=
        Measurable.of_comap_le le_rfl
      exact mp.comp ob
    · intro i F hF
      let F' := fun a : Cube ι K n => F (fun i => a (j i))
      have hf' : BM F' := by
        obtain ⟨h,C,hC,b⟩ := hF
        exact ⟨h.comp sel,C,hC,fun _ => b _⟩
      obtain ⟨Ψ,hΨ,_,e⟩ := hτ.regression_kernel hl co T {j i} hf'
      let p := (Prod.map id (fun a => columns m j a i c) : State ι K (m+n) → Label ι K (m+n) × K)
      let r : Label ι K (m+n) × K → Label ι K n × (({j i} : Set _) → K) :=
        fun b => ((Mask.suffix m n).project z b.1,fun _ => b.2)
      have hr : Measurable r := (((Mask.suffix m n).project_cont z).measurable.comp
        measurable_fst).prodMk (measurable_pi_lambda _ fun _ => measurable_snd)
      have hp : Measurable[MeasurableSpace.comap p inferInstance] p :=
        Measurable.of_comap_le le_rfl
      refine (hΨ.comp (hr.comp hp)).aestronglyMeasurable.congr
        (EventuallyEq.trans ?_ (e m σ hσ z c).symm)
      filter_upwards with a
      apply congrArg Ψ
      refine Prod.ext ?_ ?_
      · rfl
      funext w
      exact congrArg (fun w => a.2 (cat c n w)) (mem_singleton_iff.mp w.property).symm
  filter_upwards [hσ.conditional_faces co (Mask.prefix m n) z,
      hσ.conditional_faces co (Mask.suffix m n) z,ae_all_iff.mpr stable] with θ hp hs ht
  constructor
  · intro i
    rw [columnLaw,ProbabilityMeasure.toMeasure_map,Measure.map_map (measurable_pi_apply i)
      (columns_meas m j)]
    let c := (Mask.prefix m n).select z
    have e : (fun y : I → Cube ι K m => y i) ∘ columns m j =
        (Mask.prefix m n).restrict (K := K) (cat c n (j i)) := by
      funext a d
      simp only [Function.comp_apply,columns,Mask.restrict,insert_prefix]
    rw [e]
    exact hp _
  intro c
  have hm : Measurable (fun y : I → Cube ι K m => fun i => y i c) :=
    measurable_pi_lambda _ fun i => (measurable_pi_apply c).comp (measurable_pi_apply i)
  refine ⟨ht c,hm,?_⟩
  let w := (Mask.suffix m n).select z
  rw [columnLaw,ProbabilityMeasure.toMeasure_map,Measure.map_map hm (columns_meas m j),
      ← hs (cat c n w), Measure.map_map sel ((Mask.suffix m n).restrict_cont _).measurable]
  apply congrArg (Measure.map · θ.toMeasure)
  funext a i
  simp only [Function.comp_apply,columns,Mask.restrict,suffix_insert,prefix_cat]

end Dynamics.JointRotation.Join.Ordered

namespace Dynamics.JointRotation.Join.Ordered

open TopologicalSpace Topology Regression

set_option maxHeartbeats 950000
set_option synthInstance.maxSize 1024
variable {ι X K : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X}
  [IsProbabilityMeasure μ] {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ}
  [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K] [CompactSpace K]
  [MetrizableSpace K] [SecondCountableTopology K] {code : X → K}
  {u : Ultrafilter ℕ} {m : ℕ}

attribute [local instance high] labelMeas labelBorel labelCompact labelMetric

variable {hu : ∀ i, Pres μ (U i)} {hc : Measurable code}
    {σ : Measure (Label ι K m)}

namespace Regression

def translate (T : Action U code) (s : Finset (Slots ι)) (a : PairTimes ι)
    (i : s) : Cube ι K m → Cube ι K m := diagonal (T.act (move U a i.val))

omit [Fintype ι] [SecondCountableTopology K] [CompactSpace K] [MetrizableSpace K] in
theorem translate_layout (hu : ∀ i, Pres μ (U i)) (hc : Measurable code) (T : Action U code)
    (s : Finset (Slots ι)) (c : Fin m → Slots ι) {η : Measure (Cube ι K m)}
    (hx : MeasurePreserving (fun y => y c) η (μ.map code)) (a : PairTimes ι) :
    MeasurePreserving (fun y i => translate T s a i y c) η
      (keep s (pointLaw hu hc a)).toMeasure := by
  let f := fun z : K => fun i : s => T.act (move U a i.val) z
  have hf : Measurable f := measurable_pi_lambda _ fun i => (T.cont _).measurable
  refine ⟨hf.comp hx.measurable,?_⟩
  change η.map (f ∘ (fun y => y c)) = Measure.map (fun y : Slots ι → K => fun i : s => y i.val)
    (μ.map (Join.observed U code a))
  rw [← Measure.map_map hf hx.measurable,hx.map_eq,Measure.map_map hf hc,
    Measure.map_map (measurable_pi_lambda _ fun _ => measurable_pi_apply _) (observed_meas hu hc a)]
  apply congrArg (Measure.map · μ)
  funext t i
  exact (T.equiv _ t).symm.trans (congrArg code (move_apply a i.val t))

end Regression

/-- Each prefix label supports the actual translated layouts, simultaneously
for all doubled times and all choices of the retained row. -/
theorem Dist.layouts (hσ : Dist hu hc ρ u σ) (co : ∀ i j, Commute (U i) (U j))
    (T : Action U code) (s : Finset (Slots ι)) :
    ∀ᵐ θ ∂σ, (∀ a i, MeasurePreserving (translate T s a i) θ.toMeasure θ.toMeasure) ∧
      ∀ c : Fin m → Slots ι, MeasurePreserving (fun y => y c) θ.toMeasure (μ.map code) ∧
        ∀ a, MeasurePreserving (fun y i => translate T s a i y c) θ.toMeasure
          (keep s (pointLaw hu hc a)).toMeasure := by
  have first (a : PairTimes ι) (i : s) :
      ∀ᵐ θ ∂σ, MeasurePreserving (translate T s a i) θ.toMeasure θ.toMeasure := by
    let g := move U a i.val
    have comm (h : group U) : Commute h.val g.val := by
      have e : g.val = useMap U i.val ^ slot a i.val := Equiv.ext (move_apply a i.val)
      rw [e]
      cases i.val <;> exact generator_commutes co _ _ h
    have ht : Continuous (translate (m := m) T s a i) := diagonal_cont (T.cont _)
    have hatom (b : Fin m → PairTimes ι) :
        (atom hu hc b).map ht.measurable.aemeasurable = atom hu hc b := by
      apply ProbabilityMeasure.toMeasure_injective
      change (μ.map (cube U code b)).map (translate T s a i) = μ.map (cube U code b)
      have he : translate T s a i ∘ cube U code b = cube U code b ∘ g.val := by
        funext t w
        change T.act g (code ((wordMove U b w).val t)) = code ((wordMove U b w).val (g.val t))
        rw [← T.equiv,← Equiv.Perm.mul_apply,← (comm _).eq,Equiv.Perm.mul_apply]
      rw [Measure.map_map ht.measurable (cube_meas hu hc b),he,
          ← Measure.map_map (cube_meas hu hc b) (group_pres hu g).measurable,(group_pres hu g).map_eq]
    filter_upwards [hσ.on_atoms (ProbabilityMeasure.continuous_map ht) continuous_id hatom] with θ h
    exact ⟨ht.measurable,congrArg ProbabilityMeasure.toMeasure h⟩
  have second (c : Fin m → Slots ι) :
      ∀ᵐ θ ∂σ, MeasurePreserving (fun y => y c) θ.toMeasure (μ.map code) := by
    letI : MetricSpace (ProbabilityMeasure K) := metrizableSpaceMetric _
    let ν : ProbabilityMeasure K := ⟨μ.map code,isProbabilityMeasure_map hc.aemeasurable⟩
    have ht : Continuous (fun y : Cube ι K m => y c) := continuous_apply c
    have hatom (b : Fin m → PairTimes ι) :
        (atom hu hc b).map ht.measurable.aemeasurable = ν := by
      apply ProbabilityMeasure.toMeasure_injective
      change (μ.map (cube U code b)).map (fun y => y c) = μ.map code
      rw [Measure.map_map ht.measurable (cube_meas hu hc b)]
      change μ.map (code ∘ (wordMove U b c).val) = μ.map code
      rw [← Measure.map_map hc (group_pres hu _).measurable,(group_pres hu _).map_eq]
    filter_upwards [hσ.on_atoms (ProbabilityMeasure.continuous_map ht) continuous_const hatom] with θ h
    exact ⟨ht.measurable,congrArg ProbabilityMeasure.toMeasure h⟩
  filter_upwards [ae_all_iff.mpr (fun a => ae_all_iff.mpr (first a)),ae_all_iff.mpr second] with θ h v
  exact ⟨h,fun c => ⟨v c,translate_layout hu hc T s c (v c)⟩⟩

end Dynamics.JointRotation.Join.Ordered

namespace Dynamics.JointRotation.Join.Ordered

open TopologicalSpace Topology Regression

set_option maxHeartbeats 950000
set_option synthInstance.maxSize 1024
variable {ι X K : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X}
  [IsProbabilityMeasure μ] {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ}
  [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K] [CompactSpace K]
  [MetrizableSpace K] [SecondCountableTopology K] {code : X → K}
  {u : Ultrafilter ℕ} {m : ℕ}
attribute [local instance high] labelMeas labelBorel labelCompact labelMetric
variable {hu : ∀ i, Pres μ (U i)} {hc : Measurable code}
    {σ : Measure (Label ι K (m+1))} {τ : Measure (Label ι K 1)}

/-- Read the one-axis label with the slot indexing of the original layouts. -/
def flatten (θ : Label ι K 1) : ProbabilityMeasure (Slots ι → K) :=
  θ.map (measurable_pi_lambda _ fun i => measurable_pi_apply (fun _ => i)).aemeasurable

omit [CompactSpace K] [MetrizableSpace K] in
theorem flatten_cont : Continuous (flatten (ι := ι) (K := K)) :=
  ProbabilityMeasure.continuous_map (continuous_pi fun _ => continuous_apply _)

omit [Fintype ι] [TopologicalSpace K] [CompactSpace K] [MetrizableSpace K]
    [SecondCountableTopology K] [BorelSpace K] in
theorem flatten_atom (hu : ∀ i, Pres μ (U i)) (hc : Measurable code) (a : PairTimes ι) :
    flatten (atom hu hc (Fin.snoc Fin.elim0 a)) = pointLaw hu hc a := by
  apply ProbabilityMeasure.toMeasure_injective
  change (μ.map (cube U code (Fin.snoc Fin.elim0 a))).map (fun y => fun i => y (fun _ => i)) =
    μ.map (Join.observed U code a)
  rw [Measure.map_map (measurable_pi_lambda _ fun _ => measurable_pi_apply _) (cube_meas hu hc _)]
  apply congrArg (Measure.map · μ)
  funext x i
  have eq : (fun _ : Fin 1 => i) = Fin.snoc Fin.elim0 i := by
    funext j
    rw [Subsingleton.elim j (Fin.last 0)]
    exact (Fin.snoc_last (α := fun _ => Slots ι) i Fin.elim0).symm
  simp only [Function.comp_apply,eq,cube,face,List.ofFn_succ',Fin.snoc_last,
    List.ofFn_zero,List.concat_eq_append,List.prod_append,List.prod_singleton,List.prod_nil,
    one_mul,move_apply,Join.observed]

/-- Typicality can be imposed on the full ordered array before selecting the
support point. The profile events may use the whole global label. -/
theorem Dist.select_label (hσ : Dist hu hc ρ u σ) (hτ : Dist hu hc ρ u τ)
    (hl : ∀ k, Law (ρ k)) (co : ∀ i j, Commute (U i) (U j))
    (z : Fin (m+1) → Slots ι) {ν : Measure (Slots ι → K)}
    (nested : NestedLimit (fun n => twice (ρ n)) u (pointLaw hu hc) ν)
    {F : (Slots ι → K) → ℂ} (hf : Continuous F) (hn : (∫ y, F y ∂ν) ≠ 0)
    {Good : Label ι K (m+1) → Prop} (hG : ∀ᵐ θ ∂σ, Good θ)
    {J : Type} [Countable J] (P : J → Set (Label ι K (m+1))) :
    ∃ θ, Good θ ∧ RobustProfiles σ P θ ∧
      Occurs (fun n => twice (ρ n)) u (pointLaw hu hc)
        (flatten ((Mask.suffix m 1).project z θ)) ∧
      (∫ y, F y ∂(flatten ((Mask.suffix m 1).project z θ)).toMeasure) ≠ 0 := by
  letI : MeasurableSpace (ProbabilityMeasure (Slots ι → K)) := borel _
  letI : BorelSpace (ProbabilityMeasure (Slots ι → K)) := ⟨rfl⟩
  haveI := hσ.1
  haveI := hτ.1
  obtain ⟨δ,hδ,lim,bar,supp⟩ := nested
  haveI := hδ
  have hflat : MeasurePreserving (flatten (ι := ι) (K := K)) τ δ := by
    refine ⟨flatten_cont.measurable,measure_ext fun G hG => ?_⟩
    erw [integral_map flatten_cont.measurable.aemeasurable hG.aestronglyMeasurable,
      hτ.2 _ (hG.comp flatten_cont),avg,avg]
    simp only [Function.comp_apply,flatten_atom]
    exact (lim _ hG).limUnder_eq
  have hp := hflat.comp (hσ.face_label hτ hl co (Mask.suffix m 1) z)
  let L := fun t : ProbabilityMeasure (Slots ι → K) => ∫ y, F y ∂t.toMeasure
  have hL : Continuous L := continuous_law_test hf
  have test : (∫ θ, L ((flatten ∘ (Mask.suffix m 1).project z) θ) ∂σ) ≠ 0 := by
    rwa [← integral_map hp.measurable.aemeasurable hL.aestronglyMeasurable,hp.map_eq,
      show (∫ t, L t ∂δ) = _ from bar F hf]
  obtain ⟨θ,hgood,ho,hh,hr⟩ := choose_profile (r := flatten ∘ (Mask.suffix m 1).project z)
    (hp.quasiMeasurePreserving.ae supp) test hG P
  exact ⟨θ,hgood,hr,ho,hh⟩

end Dynamics.JointRotation.Join.Ordered

namespace Dynamics.JointRotation.Join.Ordered

open TopologicalSpace Regression

set_option maxHeartbeats 950000
set_option synthInstance.maxSize 1024
variable {ι X K : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X}
  [IsProbabilityMeasure μ] {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ}
  [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K] [CompactSpace K]
  [MetrizableSpace K] [SecondCountableTopology K] {code : X → K}
  {u : Ultrafilter ℕ} {m : ℕ}
attribute [local instance high] labelMeas labelBorel labelCompact labelMetric
variable {hu : ∀ i, Pres μ (U i)} {hc : Measurable code}
    {σ : Measure (Label ι K (m+1))} {τ : Measure (Label ι K 1)} {π : Measure (Label ι K m)}

/-- The portion of the retained fibre criterion concerning the joint law,
its reads and the actual layouts. A single lifted law works for every row. -/
structure PrefixLift (hu : ∀ i, Pres μ (U i)) (hc : Measurable code) (T : Action U code)
    (s : Finset (Slots ι)) (θ : ProbabilityMeasure (Slots ι → K)) (η : Label ι K m)
    (γ : ProbabilityMeasure (s → Cube ι K m)) : Prop where
  sides : Sides η.toMeasure γ
  time : ∀ a i, MeasurePreserving (translate T s a i) η.toMeasure η.toMeasure
  read : ∀ c : Fin m → Slots ι, MeasurePreserving (fun y => y c) η.toMeasure (μ.map code)
  events : ∀ c : Fin m → Slots ι, SlotEvents γ (fun y => y c)
  lift : ∀ c : Fin m → Slots ι,
    MeasurePreserving (fun y i => y i c) γ.toMeasure (keep s θ).toMeasure
  layouts : ∀ (c : Fin m → Slots ι) a,
    MeasurePreserving (fun y i => translate T s a i y c) η.toMeasure
      (keep s (pointLaw hu hc a)).toMeasure

/-- The earlier label has its unconditioned law even after the suffix
label is fixed. Thus the lift can be made on almost every prefix label.
A further conull restriction on full labels is allowed. -/
theorem Dist.prefix_lifts (hσ : Dist hu hc ρ u σ) (hτ : Dist hu hc ρ u τ)
    (hπ : Dist hu hc ρ u π) (hl : ∀ k, Law (ρ k)) (co : ∀ i j, Commute (U i) (U j))
    (T : Action U code) (s : Finset (Slots ι)) (z : Fin (m+1) → Slots ι)
    {Good : Label ι K (m+1) → Prop} (hg : ∀ᵐ ω ∂σ, Good ω) :
    ∀ᵐ β ∂τ, ∀ᵐ η ∂π, ∃ ω, Good ω ∧ (Mask.suffix m 1).project z ω = β ∧
      (Mask.prefix m 1).project z ω = η ∧ PrefixLift hu hc T s (flatten β) η
        (columnLaw (fun i : s => fun _ : Fin 1 => i.val) ω) := by
  haveI := hσ.1
  haveI := hτ.1
  haveI := hπ.1
  let j := fun i : s => fun _ : Fin 1 => i.val
  have ha := hσ.slot_events hτ hl co T z j
  have hp := hσ.face_label hπ hl co (Mask.prefix m 1) z
  have hm := hp.quasiMeasurePreserving.ae (hπ.layouts co T s)
  have hb := Measure.measurePreserving_swap.comp (hσ.blocks hπ hτ hl co z z)
  have witness := Plane.ae_sections hb.measurable (hg.and (ha.and hm))
  rw [hb.map_eq] at witness
  filter_upwards [Measure.ae_ae_of_ae_prod witness] with β hβ
  filter_upwards [hβ] with η hη
  obtain ⟨ω,hω,good,⟨side,ev⟩,pres,read⟩ := hη
  change ((Mask.suffix m 1).project z ω,(Mask.prefix m 1).project z ω) = (β,η) at hω
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hω
  refine ⟨ω,good,rfl,rfl,side,pres,fun c => (read c).1,fun c => (ev c).1,?_,
    fun c => (read c).2⟩
  intro c
  have r1 : Measurable (fun y : Cube ι K 1 => fun i : Slots ι => y (fun _ => i)) :=
    measurable_pi_lambda _ fun _ => measurable_pi_apply _
  have r2 : Measurable (fun y : Slots ι → K => fun i : s => y i.val) :=
    measurable_pi_lambda _ fun _ => measurable_pi_apply _
  erw [keep,flatten,ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,
    Measure.map_map r2 r1]
  exact (ev c).2

end Dynamics.JointRotation.Join.Ordered

namespace Dynamics.JointRotation.Join.Obstruction
open Ordered Ordered.Regression

set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 1024
attribute [local instance high] Ordered.labelMeas Ordered.labelBorel Ordered.labelCompact Ordered.labelMetric

variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X}
  [IsProbabilityMeasure μ] {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ}

/-- One supporting graph law with a nonzero retained tensor and simultaneous
lifts of every finite prefix length. All these laws use the same lattice,
ultrafilter and original sensor coding. -/
theorem selection_lifted (o : Obstruction μ U ρ) (hl : ∀ k, Law (ρ k))
    (co : ∀ i j, Commute (U i) (U j)) :
    ∃ θ : ProbabilityMeasure (Slots ι → Model U o.R),
      Occurs (fun n => twice (ρ n)) o.u o.graphs θ ∧
      tensorValue (fun j : o.s => sensor j.val) (keep o.s θ) ≠ 0 ∧
      ∀ m : ℕ, ∃ (η : Label ι (Model U o.R) m)
          (γ : ProbabilityMeasure (o.s → Cube ι (Model U o.R) m)),
        PrefixLift o.hu o.hc (shiftAction o.hb U) o.s θ η γ := by
  letI : CompactSpace (Metric.closedBall (0:ℂ) o.R) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  obtain ⟨σ,hσ⟩ := distributions o.hu o.hc hl o.u
  let z := fun (m : ℕ) (_ : Fin (m+1)) => o.i
  let T := shiftAction o.hb U
  have all (m : ℕ) : ∀ᵐ β ∂σ 1, ∃ (η : Label ι (Model U o.R) m)
      (γ : ProbabilityMeasure (o.s → Cube ι (Model U o.R) m)),
      PrefixLift o.hu o.hc T o.s (flatten β) η γ := by
    haveI := (hσ m).1
    have e := (hσ (m+1)).prefix_lifts (hσ 1) (hσ m) hl co T o.s (z m)
      (ae_of_all _ fun _ => True.intro)
    filter_upwards [e] with β hβ
    obtain ⟨η,ω,_,_,_,h⟩ := hβ.exists
    exact ⟨η,_,h⟩
  have hp := (hσ 2).face_label (hσ 1) hl co (Mask.suffix 1 1) (z 1)
  obtain ⟨ω,h,_,occ,signal⟩ := (hσ 2).select_label (hσ 1) hl co (z 1)
    o.nested o.test_cont o.test_nonzero (hp.quasiMeasurePreserving.ae (ae_all_iff.mpr all))
    (fun _ : Unit => Set.univ)
  refine ⟨_,occ,?_,h⟩
  rw [keep_value _ _ _ sensor_cont]
  exact signal

end Dynamics.JointRotation.Join.Obstruction
