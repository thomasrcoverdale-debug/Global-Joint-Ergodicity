import Dynamics.FourthPhase

/-!
# A measurable orthogonal list on varying conditional laws

Order the candidate tuples by one fixed injection into the natural numbers.
Retain a tuple at a parameter precisely when its slot correlations with all
earlier tuples vanish. Any nonzero correlation identifies the entire tuple
up to phases, so this rule loses no line even if the earlier tuple was
itself discarded.
-/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Classical InnerProductSpace ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation.Join

set_option maxHeartbeats 950000
set_option synthInstance.maxSize 1024

variable {I K Q J : Type} [Fintype I] [MeasurableSpace K] [MeasurableSpace Q]
  {ξ : Kernel Q (I → K)} [IsMarkovKernel ξ]
  {η : I → Kernel Q K} [∀ i, IsMarkovKernel (η i)] {π : Measure Q}
  {G : J → Q → I → K → ℂ}

private theorem by_rank (r : J → ℕ) {P : J → Prop}
    (step : ∀ n, (∀ l, r l < r n → P l) → P n) : ∀ n, P n :=
  fun n => (measure r).wf.induction n step

private theorem prune_ranked [Countable J] (r : J → ℕ) (hr : Function.Injective r) (hk : 3 ≤ Fintype.card I)
    (reg : ∀ᵐ q ∂π, (∀ i, MeasurePreserving (fun y => y i) (ξ q) (η i q)) ∧
      ∀ t : Finset I, t ≠ univ →
        (ξ q).map (fun y => fun i : t => y i.val) = Measure.pi (fun i : t => η i.val q))
    (mg : ∀ n i, Measurable (fun z : Q × K => G n z.1 i z.2))
    (ex : ∀ᵐ q ∂π, ∀ n, ExactProduct (ξ q) (G n q)) :
    ∃ H : J → Q → I → K → ℂ,
      (∀ n i, Measurable (fun z : Q × K => H n z.1 i z.2)) ∧
      (∀ n q i x, ‖H n q i x‖ ≤ 1) ∧
      (∀ n, r n = 0 → (∀ q i x, ‖G n q i x‖ ≤ 1) → ∀ q, H n q = G n q) ∧
      ∀ᵐ q ∂π, (∀ n, H n q = 0 ∨ (H n q = G n q ∧ ExactProduct (ξ q) (H n q))) ∧
        (∀ n l, n ≠ l → ∀ i, (∫ x, ⟪H n q i x,H l q i x⟫_ℂ ∂η i q) = 0) ∧
        ∀ n, ∃ l, ∀ i, ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ᵐ x ∂η i q, G n q i x = c * H l q i x := by
  let val (l n : J) (i : I) (q : Q) := ∫ x, ⟪G l q i x,G n q i x⟫_ℂ ∂η i q
  have mv (l n : J) (i : I) : Measurable (val l n i) := by
    have m : Measurable fun z : Q × K => ⟪G l z.1 i z.2,G n z.1 i z.2⟫_ℂ := by
      simp only [RCLike.inner_apply]
      exact (mg n i).mul (Complex.conjCLE.continuous.measurable.comp (mg l i))
    exact (m.stronglyMeasurable.integral_kernel_prod_right' (κ := η i)).measurable
  let A (n : J) := {q : Q | ∀ l, r l < r n → ∀ i, val l n i q = 0}
  have mA (n : J) : MeasurableSet (A n) := by
    unfold A
    rw [Set.setOf_forall]
    refine MeasurableSet.iInter fun l => ?_
    by_cases h : r l < r n
    · simp only [h,true_implies,Set.setOf_forall]
      exact MeasurableSet.iInter fun i => measurableSet_eq_fun (mv l n i) measurable_const
    · simp [h]
  let H (n : J) (q : Q) (i : I) (x : K) : ℂ :=
    if q ∈ A n then (if ‖G n q i x‖ ≤ 1 then G n q i x else 0) else 0
  refine ⟨H,?_,?_,?_,?_⟩
  · intro n i
    exact Measurable.ite (measurable_fst (mA n))
      (Measurable.ite (measurableSet_le (mg n i).norm measurable_const)
        (mg n i) measurable_const) measurable_const
  · intro n q i x
    unfold H
    split
    · split
      · assumption
      · simp
    · simp
  · intro n hn unit q
    have good : q ∈ A n := fun l h => (Nat.not_lt_zero _ (hn ▸ h)).elim
    funext i x
    simp [H,good,unit q i x]
  filter_upwards [reg,ex] with q hq hx
  have yes (n) (h : q ∈ A n) : H n q = G n q := by
    funext i x
    simp [H,h,(hx n).2.1]
  have no (n) (h : q ∉ A n) : H n q = 0 := by
    funext i x
    simp [H,h]
  refine ⟨?_,?_,?_⟩
  · intro n
    by_cases h : q ∈ A n
    · exact Or.inr ⟨yes n h,by rw [yes n h]; exact hx n⟩
    · exact Or.inl (no n h)
  · intro n l ne i
    by_cases hn : q ∈ A n
    · by_cases hl : q ∈ A l
      · rw [yes n hn,yes l hl]
        rcases lt_or_gt_of_ne (hr.ne ne) with lt | gt
        · exact hl n lt i
        · trans ∫ x, conj ⟪G l q i x,G n q i x⟫_ℂ ∂η i q
          · exact integral_congr_ae (ae_of_all _ fun _ => (inner_conj_symm _ _).symm)
          rw [integral_conj,show (∫ x, ⟪G l q i x,G n q i x⟫_ℂ ∂η i q) = 0 from hn l gt i,map_zero]
      · simp [no l hl]
    · simp [no n hn]
  · refine by_rank r (P := fun n => ∃ l, ∀ i, ∃ c : ℂ, ‖c‖ = 1 ∧
        ∀ᵐ x ∂η i q, G n q i x = c * H l q i x) ?_
    intro n ih
    by_cases hn : q ∈ A n
    · refine ⟨n,fun i => ⟨1,norm_one,?_⟩⟩
      rw [yes n hn]
      simp
    · change ¬ ∀ l, r l < r n → ∀ i, val l n i q = 0 at hn
      push_neg at hn
      obtain ⟨l,lt,i,hne⟩ := hn
      have ph := ((hx l).partners (hx n) hk (η := fun j => η j q) hq.1 hq.2).resolve_left
        (fun h => hne (h i))
      obtain ⟨k,hk'⟩ := ih l lt
      refine ⟨k,fun j => ?_⟩
      obtain ⟨a,ha,ea⟩ := ph j
      obtain ⟨b,hb,eb⟩ := hk' j
      refine ⟨a*b,by simp [norm_mul,ha,hb],?_⟩
      filter_upwards [ea,eb] with x e e'
      rw [e,e',mul_assoc]

theorem prune_exact [Countable J] (hk : 3 ≤ Fintype.card I)
    (reg : ∀ᵐ q ∂π, (∀ i, MeasurePreserving (fun y => y i) (ξ q) (η i q)) ∧
      ∀ t : Finset I, t ≠ univ →
        (ξ q).map (fun y => fun i : t => y i.val) = Measure.pi (fun i : t => η i.val q))
    (mg : ∀ n i, Measurable (fun z : Q × K => G n z.1 i z.2))
    (ex : ∀ᵐ q ∂π, ∀ n, ExactProduct (ξ q) (G n q)) :
    ∃ H : J → Q → I → K → ℂ,
      (∀ n i, Measurable (fun z : Q × K => H n z.1 i z.2)) ∧
      (∀ n q i x, ‖H n q i x‖ ≤ 1) ∧
      ∀ᵐ q ∂π, (∀ n, H n q = 0 ∨ (H n q = G n q ∧ ExactProduct (ξ q) (H n q))) ∧
        (∀ n l, n ≠ l → ∀ i, (∫ x, ⟪H n q i x,H l q i x⟫_ℂ ∂η i q) = 0) ∧
        ∀ n, ∃ l, ∀ i, ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ᵐ x ∂η i q, G n q i x = c * H l q i x := by
  obtain ⟨r,hr⟩ := Countable.exists_injective_nat J
  obtain ⟨H,mH,bH,_,pH⟩ := prune_ranked r hr hk reg mg ex
  exact ⟨H,mH,bH,pH⟩

/-- Include a distinguished identity entry at every parameter. -/
theorem prune_with_one [Countable J] (hk : 3 ≤ Fintype.card I)
    (reg : ∀ᵐ q ∂π, (∀ i, MeasurePreserving (fun y => y i) (ξ q) (η i q)) ∧
      ∀ t : Finset I, t ≠ univ →
        (ξ q).map (fun y => fun i : t => y i.val) = Measure.pi (fun i : t => η i.val q))
    (mg : ∀ n i, Measurable (fun z : Q × K => G n z.1 i z.2))
    (ex : ∀ᵐ q ∂π, ∀ n, ExactProduct (ξ q) (G n q)) :
    ∃ H : Option J → Q → I → K → ℂ,
      (∀ n i, Measurable (fun z : Q × K => H n z.1 i z.2)) ∧
      (∀ n q i x, ‖H n q i x‖ ≤ 1) ∧
      (∀ q i x, H none q i x = 1) ∧
      ∀ᵐ q ∂π, (∀ n, H n q = 0 ∨ ExactProduct (ξ q) (H n q)) ∧
        (∀ n l, n ≠ l → ∀ i, (∫ x, ⟪H n q i x,H l q i x⟫_ℂ ∂η i q) = 0) ∧
        ∀ n, ∃ l, ∀ i, ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ᵐ x ∂η i q, G n q i x = c * H l q i x := by
  obtain ⟨e,he⟩ := Countable.exists_injective_nat J
  let r : Option J → ℕ := fun n => n.elim 0 (fun j => e j + 1)
  have hr : Function.Injective r := by
    intro n l h
    cases n <;> cases l <;> simp [r,he.eq_iff] at h ⊢
    exact h
  let V : Option J → Q → I → K → ℂ := fun n => n.elim (fun _ _ _ => 1) G
  have mV (n : Option J) (i : I) : Measurable (fun z : Q × K => V n z.1 i z.2) := by
    cases n
    · exact measurable_const
    · exact mg _ _
  have eV : ∀ᵐ q ∂π, ∀ n, ExactProduct (ξ q) (V n q) := by
    filter_upwards [ex] with q hq
    rintro (_|n)
    · exact ⟨fun _ => measurable_const,fun _ _ => norm_one,1,norm_one,by simp [V]⟩
    · exact hq n
  obtain ⟨H,mH,bH,fixed,pH⟩ := prune_ranked r hr hk reg mV eV
  refine ⟨H,mH,bH,?_,?_⟩
  · intro q i x
    rw [fixed none rfl (fun _ _ _ => norm_one.le)]
    rfl
  filter_upwards [pH] with q hq
  exact ⟨fun n => (hq.1 n).imp_right And.right,hq.2.1,fun n => hq.2.2 (some n)⟩

end Dynamics.JointRotation.Join
