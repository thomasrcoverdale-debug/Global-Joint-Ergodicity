import Dynamics.EightFamiliesCycles
import Dynamics.NextFixed

/-! # Convergence on one cell of finite cycles

The component law only needs the return powers to be individually
ergodic. The original transformations need not preserve the cell law.
Residue classes can have different periods in every slot. -/
open Filter MeasureTheory Topology Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Sequences.Residues
open Kuca Diagonal Convergence
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 2000
variable {ι X : Type} [Fintype ι] [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {U : ι → Equiv.Perm X}
    {a : ι → ℕ → ℤ} {q : ι → ℕ} {f : ι → X → ℂ}

def A (U : ι → Equiv.Perm X) (q : ι → ℕ) (i : ι) : Equiv.Perm X := (U i)^(q i)
def G (U : ι → Equiv.Perm X) (f : ι → X → ℂ) {q : ι → ℕ}
    (r : ∀ i, Fin (q i)) (i : ι) (x : X) := f i ((U i ^ (r i).val) x)

def cycleMean (μ : Measure X) (T : Equiv.Perm X) (q : ℕ) (g : X → ℂ) : ℂ :=
  (∑ r : Fin q, ∫ y, g ((T ^ r.val) y) ∂μ) / q

omit [MeasurableSpace X] [Fintype ι] in
theorem unique (a : ι → ℕ → ℤ) (hq : ∀ i, 0 < q i) (n : ℕ) :
    ∃! r : ∀ i, Fin (q i), hit a q r n := by
  have nn (i) := Int.emod_nonneg (a i n) (show (q i:ℤ) ≠ 0 by exact_mod_cast (hq i).ne')
  have lt (i) := Int.emod_lt_of_pos (a i n) (show (0:ℤ) < q i by exact_mod_cast hq i)
  let r : ∀ i, Fin (q i) := fun i => ⟨(a i n % q i).toNat,by have := lt i; have hnn := nn i; omega⟩
  have hr : hit a q r n := fun i => (Int.toNat_of_nonneg (nn i)).symm
  refine ⟨r,hr,?_⟩
  intro t ht
  exact funext fun i => Fin.ext (by exact_mod_cast (ht i).symm.trans (hr i))

omit [MeasurableSpace X] in
theorem reassemble (a : ι → ℕ → ℤ) (hq : ∀ i, 0 < q i) (U : ι → Equiv.Perm X)
    (f : ι → X → ℂ) (x : X) (N : ℕ) :
    (∑ r : ∀ i, Fin (q i), mean N (fun n => if hit a q r (n+1) then
      tensor (A U q) (G U f r) (rows (divided a q) n) x else 0)) = plain a U f N x := by
  unfold mean plain
  rw [← sum_div,sum_comm]
  apply congrArg (· / (N:ℂ))
  refine sum_congr rfl fun n _ => ?_
  obtain ⟨r,hr,un⟩ := unique a hq (n+1)
  rw [sum_eq_single r (fun t _ ht => if_neg fun h => ht (un t h))
    (fun h => False.elim (h (mem_univ _))),if_pos hr]
  refine prod_congr rfl fun i _ => ?_
  have e : a i (n+1) = (r i).val + (q i:ℤ) * (a i (n+1) / q i) := by
    rw [← hr i,Int.emod_add_ediv]
  change f i ((U i ^ (r i).val) (((U i ^ q i) ^ (a i (n+1) / q i)) x)) =
    f i ((U i ^ a i (n+1)) x)
  conv_rhs => rw [e,zpow_add,zpow_mul,zpow_natCast,zpow_natCast]
  rfl

omit [Fintype ι] [IsProbabilityMeasure μ] in
theorem lp_sum {J : Type} (t : Finset J) (c : J → ℂ) (v : J → Lp ℂ 2 μ)
    (w : J → X → ℂ) (e : ∀ j, ⇑(v j) =ᵐ[μ] w j) :
    ⇑(∑ j ∈ t, c j • v j : Lp ℂ 2 μ) =ᵐ[μ] fun x => ∑ j ∈ t, c j * w j x := by
  induction t using Finset.induction_on with
  | empty => simpa using Lp.coeFn_zero ℂ 2 μ
  | @insert j s hj ih =>
    rw [sum_insert hj]
    filter_upwards [Lp.coeFn_add (c j • v j) (∑ k ∈ s, c k • v k),
      Lp.coeFn_smul (c j) (v j),ih,e j] with x hx h₁ h₂ h₃
    simp only [hx,Pi.add_apply,h₁,Pi.smul_apply,smul_eq_mul,h₂,h₃,sum_insert hj]

omit [IsProbabilityMeasure μ] in
theorem plain_bm (a : ι → ℕ → ℤ) (hu : ∀ i, Measurable ⇑(U i))
    (hi : ∀ i, Measurable ⇑(U i)⁻¹) (hf : ∀ i, BM (f i)) (N : ℕ) :
    BM (plain a U f N) := by
  choose C hC b using fun i => (hf i).2
  exact ⟨(Finset.measurable_sum _ fun n _ => tensor_measurable hu hi
      (fun i => (hf i).1) (rows a n)).div_const _,
    _,prod_nonneg (fun i _ => hC i),plain_bound a U hC b N⟩

theorem powers (h : Fourier a) (hq : ∀ i, 0 < q i) (he : ∀ i, Ergodic (U i ^ q i) μ)
    (hu : ∀ i, Measurable ⇑(U i)) (hi : ∀ i, Measurable ⇑(U i)⁻¹)
    (co : ∀ i j, Commute (U i) (U j)) (hf : ∀ i, BM (f i)) :
    Tendsto (fun N => element μ (plain a U f N)) atTop
      (𝓝 (element μ (fun _ => ∏ i, cycleMean μ (U i) (q i) (f i)))) := by
  let V := A U q
  let R := (i : ι) → Fin (q i)
  let v (r : R) (N : ℕ) := avg μ V (G U f r) (masses (conditional a r N))
  let u (r : R) := ∏ i, ∫ y, G U f r i y ∂μ
  have hi' (i) : Measurable ⇑(V i)⁻¹ := by
    simpa [V,A] using measurable_iter (U i) (hu i) (hi i) (-(q i:ℤ))
  have hp (i) := Pres.of_ergodic (he i) (hi' i)
  have co' (i j) : Commute (V i) (V j) := ((co i j).pow_left _).pow_right _
  have b (r : R) (i) : BM (G U f r i) := by
    obtain ⟨m,C,hC,bd⟩ := hf i
    refine ⟨m.comp ?_,C,hC,fun x => bd _⟩
    simpa using measurable_iter (U i) (hu i) (hi i) ((r i).val:ℤ)
  have lim (r : R) : Tendsto (v r) atTop (𝓝 (element μ (fun _ => u r))) :=
    (theorem_A law).mpr (cancellation h hq r) μ V he hi' co' (G U f r)
      (fun i => (b r i).essential)
  have t := tendsto_finset_sum univ fun r _ => (weight_tendsto h hq r).smul (lim r)
  have c (z : ℂ) : ⇑(element μ (fun _ => z)) =ᵐ[μ] fun _ => z :=
    element_ae ⟨measurable_const,‖z‖,norm_nonneg _,fun _ => le_rfl⟩
  have e : (∑ r : R, mass q • element μ (fun _ => u r)) =
      element μ (fun _ => ∏ i, cycleMean μ (U i) (q i) (f i)) := by
    apply Lp.ext
    refine (lp_sum univ (fun _ => mass q) (fun r : R => element μ (fun _ => u r))
      (fun r _ => u r) (fun r => c (u r))).trans ?_
    refine EventuallyEq.trans (ae_of_all μ fun x => ?_) (c _).symm
    simp only [cycleMean,prod_div_distrib,Fintype.prod_sum,← mul_sum,mass,u,G]
    rw [div_eq_inv_mul]
  rw [e] at t
  refine t.congr' ?_
  filter_upwards [eventually_all.mpr fun r : R => eventual h hq r] with N hn
  apply Lp.ext
  have rep (r : R) : ⇑(v r N) =ᵐ[μ] raw (masses (conditional a r N)) V (G U f r) :=
    (masses_dom (law N)).rep hp (b r)
  refine (lp_sum univ (fun r => weight a r N) (fun r => v r N) _ rep).trans ?_
  refine EventuallyEq.trans (ae_of_all μ fun x => ?_) (element_ae (plain_bm a hu hi hf N)).symm
  refine Eq.trans ?_ (reassemble a hq U f x N)
  exact sum_congr rfl fun r _ => apply_weight (hn r) (fun m => tensor V (G U f r) m x)

end Dynamics.JointRotation.Sequences.Residues
