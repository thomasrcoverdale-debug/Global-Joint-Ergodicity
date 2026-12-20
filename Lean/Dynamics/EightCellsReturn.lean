import Dynamics.JRotationBM
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Probability.ConditionalProbability

/-! # Ergodic first return on a finite permuted partition

A strictly invariant set for the return map determines the event of visiting
its part of the chosen cell at arbitrarily large times. This event is
strictly invariant on the whole space, even though the permutation law for
cells holds only almost everywhere. On the cell it agrees almost everywhere
with the original set, since all visits occur at multiples of the period.
-/
open MeasureTheory ProbabilityTheory Filter
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Cells
set_option maxHeartbeats 850000

variable {X : Type} [MeasurableSpace X] {ν : Measure X} {k : ℕ} {c : X → Fin k}
    {T : Equiv.Perm X} {σ : Equiv.Perm (Fin k)}

private theorem mp (ht : Pres ν T) (n : ℕ) : MeasurePreserving ⇑(T ^ n) ν ν := by
  simpa only [zpow_natCast] using ht (n:ℤ)

private theorem orbit (ht : Pres ν T) (perm : ∀ᵐ x ∂ν, c (T x) = σ (c x)) :
    ∀ᵐ x ∂ν, ∀ n : ℕ, c ((T ^ n) x) = (σ ^ n) (c x) := by
  refine ae_all_iff.mpr fun n => ?_
  induction n with
  | zero => exact ae_of_all _ fun _ => rfl
  | succ n ih =>
    filter_upwards [ih,(mp ht n).quasiMeasurePreserving.ae perm] with x hx he
    rw [pow_succ',pow_succ',Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,he,hx]

private def visits (T : Equiv.Perm X) (s : Set X) : Set X :=
  ⋂ N : ℕ, ⋃ n : ℕ, ⋃ (_ : N ≤ n), ⇑(T ^ n) ⁻¹' s

private theorem visits_meas (ht : Pres ν T) {s : Set X} (hs : MeasurableSet s) :
    MeasurableSet (visits T s) :=
  MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun n =>
    MeasurableSet.iUnion fun _ => (mp ht n).measurable hs

omit [MeasurableSpace X] in
private theorem visits_iff {s : Set X} {x : X} :
    x ∈ visits T s ↔ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ (T ^ n) x ∈ s := by
  simp [visits]

omit [MeasurableSpace X] in
private theorem visits_invariant (T : Equiv.Perm X) (s : Set X) :
    T ⁻¹' visits T s = visits T s := by
  ext x
  rw [Set.mem_preimage,visits_iff,visits_iff]
  constructor
  · intro h N
    obtain ⟨n,hn,e⟩ := h N
    exact ⟨n+1,by omega,by rw [pow_succ,Equiv.Perm.mul_apply]; exact e⟩
  · intro h N
    obtain ⟨n,hn,e⟩ := h (N+1)
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rw [pow_succ,Equiv.Perm.mul_apply] at e
    exact ⟨m,by omega,e⟩

private theorem period (σ : Equiv.Perm (Fin k)) (i : Fin k) :
    ∃ q : ℕ, 0 < q ∧ ∀ n : ℕ, (σ ^ n) i = i ↔ q ∣ n := by
  have e : Function.IsPeriodicPt σ (orderOf σ) i := by
    change σ^[orderOf σ] i = i
    rw [← Equiv.Perm.coe_pow,pow_orderOf_eq_one]
    rfl
  refine ⟨Function.minimalPeriod σ i,e.minimalPeriod_pos (orderOf_pos σ),?_⟩
  intro n
  rw [Equiv.Perm.coe_pow]
  exact Function.isPeriodicPt_iff_minimalPeriod_dvd

omit [MeasurableSpace X] in
private theorem visits_cell {q : ℕ} (hq : 0 < q) {i : Fin k}
    (cyc : ∀ n : ℕ, (σ ^ n) i = i ↔ q ∣ n)
    {x : X} (xi : c x = i) (ox : ∀ n : ℕ, c ((T ^ n) x) = (σ ^ n) (c x))
    {s : Set X} (h : ⇑(T ^ q) ⁻¹' s = s) :
    x ∈ visits T ((c ⁻¹' {i}) ∩ s) ↔ x ∈ s := by
  have ret (n : ℕ) : (T ^ (q*n)) x ∈ s ↔ x ∈ s := by
    rw [pow_mul,Equiv.Perm.coe_pow]
    exact Set.ext_iff.mp (Function.IsFixedPt.preimage_iterate h n) x
  rw [visits_iff]
  constructor
  · intro a
    obtain ⟨n,_,hn,hs⟩ := a 0
    change c ((T ^ n) x) = i at hn
    rw [ox,xi] at hn
    obtain ⟨m,rfl⟩ := (cyc _).mp hn
    exact (ret m).mp hs
  · intro hs N
    refine ⟨q*N,Nat.le_mul_of_pos_left N hq,?_,(ret _).mpr hs⟩
    change c ((T ^ (q*N)) x) = i
    rw [ox,xi]
    exact (cyc _).mpr (dvd_mul_right _ _)

theorem return_probability [IsProbabilityMeasure ν] (hc : Measurable c)
    (hp : ∀ i, 0 < ν (c ⁻¹' {i})) (ht : Pres ν T) (σ : Equiv.Perm (Fin k))
    (perm : ∀ᵐ x ∂ν, c (T x) = σ (c x))
    (inv : ∀ s : Set X, MeasurableSet s → T ⁻¹' s = s →
      ∃ d : Set (Fin k), s =ᵐ[ν] c ⁻¹' d) (i : Fin k) :
    IsProbabilityMeasure ν[|c ⁻¹' {i}] ∧
    ∃ q : ℕ, 0 < q ∧ Ergodic (T ^ q) (ν[|c ⁻¹' {i}]) := by
  obtain ⟨q,hq,cyc⟩ := period σ i
  let C := c ⁻¹' {i}
  have hm : MeasurableSet C := hc (measurableSet_singleton i)
  refine ⟨cond_isProbabilityMeasure (hp i).ne',?_⟩
  have eq : ⇑(T ^ q) ⁻¹' C =ᵐ[ν] C := by
    filter_upwards [orbit ht perm] with x hx
    apply propext
    change c ((T ^ q) x) = i ↔ c x = i
    rw [hx]
    exact ((σ^q).injective.eq_iff' ((cyc q).mpr dvd_rfl))
  have mpq := (mp ht q).restrict_preimage hm
  rw [Measure.restrict_congr_set eq] at mpq
  refine ⟨q,hq,mpq.smul_measure (ν C)⁻¹,⟨?_⟩⟩
  intro s hs h
  obtain ⟨d,hd⟩ := inv _ (visits_meas ht (hm.inter hs)) (visits_invariant _ _)
  have law : ν[|C] ≪ ν := cond_absolutelyContinuous
  have e : ∀ᵐ x ∂ν[|C], x ∈ s ↔ i ∈ d := by
    filter_upwards [ae_cond_mem hm,law.ae_le (orbit ht perm),law.ae_eq hd] with x xi hx he
    change c x = i at xi
    rw [← visits_cell hq cyc xi hx h]
    change (x ∈ visits T (C ∩ s)) ↔ _
    exact (iff_of_eq he).trans (by change c x ∈ d ↔ i ∈ d; rw [xi])
  rw [eventuallyConst_set]
  by_cases hi : i ∈ d
  · exact Or.inl (e.mono fun _ hex => hex.mpr hi)
  · exact Or.inr (e.mono fun _ hex => mt hex.mp hi)

theorem return_ergodic [IsProbabilityMeasure ν] (hc : Measurable c)
    (hp : ∀ i, 0 < ν (c ⁻¹' {i})) (ht : Pres ν T) (σ : Equiv.Perm (Fin k))
    (perm : ∀ᵐ x ∂ν, c (T x) = σ (c x))
    (inv : ∀ s : Set X, MeasurableSet s → T ⁻¹' s = s →
      ∃ d : Set (Fin k), s =ᵐ[ν] c ⁻¹' d) (i : Fin k) :
    ∃ q : ℕ, 0 < q ∧ Ergodic (T ^ q) (ν[|c ⁻¹' {i}]) :=
  (return_probability hc hp ht σ perm inv i).2

end Dynamics.JointRotation.Cells
