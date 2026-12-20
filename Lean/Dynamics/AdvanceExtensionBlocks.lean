import Dynamics.AdvanceExtensionFaces

/-! Independence of prefix and suffix graphs, including the empty prefix
and empty suffix. This concerns global labels with random graph laws,
not independence of the corresponding sets of states. -/

open MeasureTheory Filter Topology TopologicalSpace ProbabilityTheory
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Ordered

variable {P : Type} {q : ℕ → P → ℝ} {u : Ultrafilter ℕ} {m n : ℕ}

def lastAvg (q : ℕ → P → ℝ) (u : Ultrafilter ℕ) (F : P → ℂ) :=
  limUnder (u : Filter ℕ) (fun k => expect (q k) F)

theorem last_tendsto (hq : ∀ k, prob (q k)) {F : P → ℂ} {C : ℝ} (hF : ∀ a, ‖F a‖ ≤ C) :
    Tendsto (fun k => expect (q k) F) (u : Filter ℕ) (𝓝 (lastAvg q u F)) :=
  lim_bounded u (fun k => (bounded_sum (hq k) hF).2)

theorem last_bound (hq : ∀ k, prob (q k)) {F : P → ℂ} {C : ℝ} (hF : ∀ a, ‖F a‖ ≤ C) :
    ‖lastAvg q u F‖ ≤ C :=
  le_of_tendsto (last_tendsto hq hF).norm (Eventually.of_forall fun k => (bounded_sum (hq k) hF).2)

theorem last_mul (hq : ∀ k, prob (q k)) {F : P → ℂ} {C : ℝ} (hF : ∀ a, ‖F a‖ ≤ C)
    (b : ℂ) : lastAvg q u (fun a => b * F a) = b * lastAvg q u F :=
  (((last_tendsto hq hF).const_mul b).congr fun _ => (expect_mul _).symm).limUnder_eq

theorem avg_mul (hq : ∀ k, prob (q k)) (u : Ultrafilter ℕ)
    {F : (Fin m → P) → ℂ} {C : ℝ} (hF : ∀ a, ‖F a‖ ≤ C)
    (b : ℂ) : avg q u m (fun a => b * F a) = b * avg q u m F := by
  induction m with
  | zero => rfl
  | succ m ih =>
    let G (a : Fin m → P) (p : P) := F (Fin.snoc a p)
    have h (a) : ∀ p, ‖G a p‖ ≤ C := fun p => hF _
    rw [avg,avg]
    refine Eq.trans ?_ (ih (F := fun a => lastAvg q u (G a)) (fun a => last_bound hq (h a)))
    exact congrArg (avg q u m) (funext fun a => last_mul hq (h a) b)

def Mask.prefix (m : ℕ) : (n : ℕ) → Mask m (m+n)
  | 0 => all m
  | n+1 => (Mask.prefix m n).skip
where
  all : (d : ℕ) → Mask d d
  | 0 => .nil
  | d+1 => (all d).keep

def Mask.suffix (m : ℕ) : (n : ℕ) → Mask n (m+n)
  | 0 => none m
  | n+1 => (suffix m n).keep
where
  none : (d : ℕ) → Mask 0 d
  | 0 => .nil
  | d+1 => (none d).skip

theorem avg_blocks (hq : ∀ k, prob (q k)) (u : Ultrafilter ℕ)
    {F : (Fin m → P) → ℂ} {G : (Fin n → P) → ℂ} {C D : ℝ}
    (hF : ∀ a, ‖F a‖ ≤ C) (hG : ∀ a, ‖G a‖ ≤ D) :
    avg q u (m+n) (fun a =>
      F ((Mask.prefix m n).select a) * G ((Mask.suffix m n).select a)) =
      avg q u m F * avg q u n G := by
  induction n with
  | zero =>
    have h0 (a : Fin m → P) : (Mask.suffix m 0).select a = Fin.elim0 :=
      funext fun i => Fin.elim0 i
    have h := avg_mul (m := m+0) hq u (F := fun a => F ((Mask.prefix m 0).select a))
      (fun a => hF _) (G Fin.elim0)
    rw [(Mask.prefix m 0).avg_select q hq] at h
    simp only [Nat.add_zero,h0,avg,mul_comm (G Fin.elim0)] at h ⊢
    exact h
  | succ n ih =>
    let J (a : Fin n → P) (p : P) := G (Fin.snoc a p)
    have h (a) : ∀ p, ‖J a p‖ ≤ D := fun p => hG _
    simp only [Nat.add_succ,avg]
    refine Eq.trans ?_ (ih (G := fun a => lastAvg q u (J a)) (fun a => last_bound hq (h a)))
    apply congrArg (avg q u _)
    funext a
    simp only [Mask.prefix,Mask.suffix,Mask.select,Fin.init_snoc,Fin.snoc_last]
    refine Eq.trans ?_ (last_mul (u := u) hq (h ((Mask.suffix m n).select a))
      (F ((Mask.prefix m n).select a)))
    apply congrArg (limUnder (u : Filter ℕ))
    funext k
    apply congrArg (expect (q k))
    funext p
    exact congrArg (fun r => F ((Mask.prefix m n).select a) *
      G (Fin.snoc ((Mask.suffix m n).select a) r))
      (Fin.snoc_last (α := fun _ => P) p a)


theorem pair_ext {A B : Type} [TopologicalSpace A] [MetrizableSpace A] [MeasurableSpace A]
    [BorelSpace A] [TopologicalSpace B] [MetrizableSpace B] [MeasurableSpace B]
    [BorelSpace B] {μ ν : Measure (A × B)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ F : A → ℂ, Continuous F → ∀ G : B → ℂ, Continuous G →
      (∫ z, F z.1 * G z.2 ∂μ) = ∫ z, F z.1 * G z.2 ∂ν) : μ = ν := by
  let tag (z : A × B) : A × (Unit → B) := (z.1,fun _ => z.2)
  let back (z : A × (Unit → B)) := (z.1,z.2 ())
  have ht : Measurable tag := measurable_fst.prodMk (measurable_pi_lambda _ fun _ => measurable_snd)
  have hb : Measurable back :=
    measurable_fst.prodMk ((measurable_pi_apply ()).comp measurable_snd)
  have he : μ.map tag = ν.map tag := by
    refine tagged_ext fun F hF G hG => ?_
    simp only [Fintype.prod_unique]
    have hm : Measurable (fun z : A × (Unit → B) => F z.1 * G default (z.2 default)) :=
      (hF.measurable.comp measurable_fst).mul
        ((hG _).measurable.comp ((measurable_pi_apply _).comp measurable_snd))
    rw [integral_map ht.aemeasurable hm.aestronglyMeasurable,
        integral_map ht.aemeasurable hm.aestronglyMeasurable]
    exact h F hF _ (hG _)
  have hh := congrArg (Measure.map back) he
  rwa [Measure.map_map hb ht,Measure.map_map hb ht,show back ∘ tag = id from rfl,
    Measure.map_id,Measure.map_id] at hh

variable {ι X K : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X}
  [IsProbabilityMeasure μ] {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ}
  [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K] [CompactSpace K]
  [MetrizableSpace K] [SecondCountableTopology K] {code : X → K}

attribute [local instance high] labelMeas labelBorel labelCompact labelMetric

variable {hu : ∀ i, Pres μ (U i)} {hc : Measurable code}
    {σ : Measure (Label ι K (m+n))} {τ : Measure (Label ι K m)} {η : Measure (Label ι K n)}

/-- The second suffix-law requirement for the initial graph globals. -/
theorem Dist.blocks (hσ : Dist hu hc ρ u σ) (hτ : Dist hu hc ρ u τ)
    (hη : Dist hu hc ρ u η) (hl : ∀ k, Law (ρ k)) (co : ∀ i j, Commute (U i) (U j))
    (z w : Fin (m+n) → Slots ι) :
    MeasurePreserving (fun θ => ((Mask.prefix m n).project z θ,(Mask.suffix m n).project w θ))
      σ (τ.prod η) := by
  haveI := hσ.1
  haveI := hτ.1
  haveI := hη.1
  have hp := ((Mask.prefix m n).project_cont (K := K) z).prodMk
    ((Mask.suffix m n).project_cont (K := K) w)
  refine ⟨hp.measurable,pair_ext fun F hF G hG => ?_⟩
  have ht : Continuous (fun z : Label ι K m × Label ι K n => F z.1 * G z.2) :=
    (hF.comp continuous_fst).mul (hG.comp continuous_snd)
  erw [integral_map hp.measurable.aemeasurable ht.aestronglyMeasurable,
    integral_prod_mul F G,hσ.2 _ (ht.comp hp),hτ.2 _ hF,hη.2 _ hG]
  simp only [Function.comp_apply,Mask.project_atom co]
  obtain ⟨C,hC⟩ := (isCompact_range hF.norm).bddAbove
  obtain ⟨D,hD⟩ := (isCompact_range hG.norm).bddAbove
  exact avg_blocks (F := fun a => F (atom hu hc a)) (G := fun a => G (atom hu hc a))
    (q := fun k => twice (ρ k)) (fun k => double_prob (q := ρ k) (hl k)) u
    (fun a => hC (Set.mem_range_self _)) (fun a => hD (Set.mem_range_self _))

end Dynamics.JointRotation.Join.Ordered
