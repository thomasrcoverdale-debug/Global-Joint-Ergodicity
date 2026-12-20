import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! # Isolating the names and recovering small displacements
The analytic conclusion of Lemma 7.3, followed by the Steinhaus
step of Lemma 8.1. -/
noncomputable section
namespace Dynamics.Joint.Strip
open MeasureTheory Filter Topology
open scoped Pointwise Classical

/-- Each name has finite multiplicity and is isolated in the range.
A single positive continuous coordinate with square summable values
suffices, even if the whole family has no uniform separation. -/
theorem isolate {A H : Type} [MetricSpace H] (w : A → H) (f : H → ℝ)
    (hf : Continuous f) (pos : ∀ i, 0 < f (w i))
    (s : Summable (fun i => (f (w i)) ^ 2)) (j : A) :
    {i | w i = w j}.Finite ∧ ∃ η > (0:ℝ), ∀ i, dist (w i) (w j) < η → w i = w j := by
  let u := f (w j) / 2
  have h : 0 < u := half_pos (pos j)
  have small : ∀ᶠ i in cofinite, (f (w i))^2 < u^2 :=
    s.tendsto_cofinite_zero.eventually (gt_mem_nhds (pow_pos h 2))
  have finite : {i | u < f (w i)}.Finite := by
    apply (eventually_cofinite.mp small).subset
    intro i hi
    change u < f (w i) at hi
    exact not_lt.mpr (pow_le_pow_left₀ h.le hi.le 2)
  have b : u < f (w j) := half_lt_self (pos j)
  refine ⟨finite.subset ?_,?_⟩
  · intro i hi
    change w i = w j at hi
    exact show u < f (w i) from hi.symm ▸ b
  let S := (w '' {i | u < f (w i)}) \ {w j}
  have closed : IsClosed S := ((finite.image w).subset (show S ⊆ _ from fun _ h => h.1)).isClosed
  have neigh : {x | u < f x} ∩ Sᶜ ∈ 𝓝 (w j) :=
    inter_mem ((isOpen_lt continuous_const hf).mem_nhds b)
      (closed.isOpen_compl.mem_nhds (by simp [S]))
  obtain ⟨η,hη,sub⟩ := Metric.mem_nhds_iff.mp neigh
  refine ⟨η,hη,fun i hi => ?_⟩
  have h' := sub (Metric.mem_ball.mpr hi)
  refine Classical.byContradiction (fun hn => ?_)
  exact h'.2 ⟨⟨i,h'.1,rfl⟩,hn⟩

variable {K Q H : Type} [AddCommGroup K] [TopologicalSpace K]
    [IsTopologicalAddGroup K] [LocallyCompactSpace K] [MeasurableSpace K]
    [BorelSpace K] [AddCommGroup Q] [AddAction Q H]
    {μ : Measure K} [μ.IsAddHaarMeasure] [μ.InnerRegular]

/-- Distinct source groups over two translates are compared through
one target group. The chosen target and lift can vary with the
displacement and with the fibre. -/
theorem small_motion
    (G : K → Type) [∀ z, AddCommGroup (G z)] (w : ∀ z, G z → H)
    (A : ℕ → Set K) (meas : ∀ n, MeasurableSet (A n))
    (pos : 0 < μ (⋃ n, A n))
    (U : Set Q) (D : ℕ → K → Q)
    (small : ∀ n, ∀ a ∈ A n, ∀ b ∈ A n, D n a - D n b ∈ U)
    (good : ∀ n, ∀ a ∈ A n, ∀ b ∈ A n, ∀ᵐ z ∂μ,
      ∃ (T : Type) (_ : AddCommGroup T) (v : T → H),
       (∃ e : G (a+z) ≃+ T, ∀ x, v (e x) = D n a +ᵥ w (a+z) x) ∧
       (∃ e : G (b+z) ≃+ T, ∀ x, v (e x) = D n b +ᵥ w (b+z) x)) :
    ∀ᶠ δ in 𝓝 (0:K), ∃ R ∈ U, ∀ᵐ z ∂μ, ∃ e : G z ≃+ G (δ+z),
       ∀ x, w (δ+z) (e x) = R +ᵥ w z x := by
  obtain ⟨n,hn⟩ : ∃ n, 0 < μ (A n) := by
    by_contra! h
    exact pos.ne' (measure_iUnion_null (fun i => nonpos_iff_eq_zero.mp (h i)))
  filter_upwards [Measure.sub_mem_nhds_zero_of_addHaar_pos μ (A n) (meas n) hn] with δ hd
  obtain ⟨b,hb,a,ha,rfl⟩ := hd
  refine ⟨D n a - D n b,small n a ha b hb,?_⟩
  have h := (measurePreserving_add_left μ (-a)).quasiMeasurePreserving.ae
    (good n a ha b hb)
  filter_upwards [h] with y hy
  obtain ⟨T,ta,v,hy⟩ := hy
  rw [add_neg_cancel_left, ← add_assoc b, ← sub_eq_add_neg] at hy
  obtain ⟨⟨e,he⟩,⟨e',he'⟩⟩ := hy
  refine ⟨e.trans e'.symm,fun x => ?_⟩
  have eq := he' (e'.symm (e x))
  rw [e'.apply_symm_apply,he] at eq
  change w _ (e'.symm (e x)) = _
  calc
    _ = -D n b +ᵥ (D n b +ᵥ w _ (e'.symm (e x))) := by
        rw [← add_vadd, neg_add_cancel, zero_vadd]
    _ = _ := by rw [← eq,← add_vadd,show -D n b + D n a = D n a - D n b by abel]

end Dynamics.Joint.Strip

