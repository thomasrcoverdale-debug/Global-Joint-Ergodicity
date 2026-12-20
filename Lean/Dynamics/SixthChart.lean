import Dynamics.FourthEnumerate
import Dynamics.FifthTransportProfile

/-! # Exact tuples with their normalized chart codes retained

The v4 enumeration discarded the chart and its index after decoding.
Keep the Borel domains and canonical codes so that two independent
draws in a given chart can be compared before taking conditional laws.
The chart lemmas here adapt the internal lemmas of FourthEnumerate. -/
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Classical InnerProductSpace
noncomputable section
namespace Dynamics.JointRotation.Join.LocalChart
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1250000

variable {I K Q : Type} [Fintype I] [MeasurableSpace K] [MeasurableSpace Q]
  {ξ : Kernel Q (I → K)} [IsMarkovKernel ξ] {π : Measure Q}
  {η : I → Kernel Q K} [∀ i, IsMarkovKernel (η i)] {F : ℕ → K → ℂ}

def ChartRel (ξ : Kernel Q (I → K)) (η : I → Kernel Q K) (F : ℕ → K → ℂ)
    (j : I → ℕ) (q : Q) (a : I → ℕ → ℕ) : Prop :=
  ExactProduct (ξ q) (fun i => decode F (a i)) ∧
  ∀ i, PhaseChart (η i q) F (j i) (decode F (a i)) ∧
    FirstCode (η i q) F (decode F (a i)) (a i)

private theorem chartRel_meas (hF : ∀ n, BM (F n)) (j : I → ℕ) :
    MeasurableSet {z : Q × (I → ℕ → ℕ) | ChartRel ξ η F j z.1 z.2} := by
  let W := Q × (I → ℕ → ℕ)
  let v := fun z : W => fun i => decode F (z.2 i)
  have mc i : Measurable (fun z : W => z.2 i) := (measurable_pi_apply _).comp measurable_snd
  have mv i : Measurable (fun z : W × K => v z.1 i z.2) :=
    (decode_meas hF).comp (((mc i).comp measurable_fst).prodMk measurable_snd)
  have m := exactProduct_meas (ξ.comap (Prod.fst : W → Q) measurable_fst) (v := v)
    mv (fun _ _ _ => decode_unit _ _ _)
  unfold ChartRel
  refine m.inter ?_
  change MeasurableSet {z : W | ∀ i, PhaseChart (η i z.1) F (j i) (v z i) ∧
    FirstCode (η i z.1) F (v z i) (z.2 i)}
  rw [Set.setOf_forall]
  apply MeasurableSet.iInter
  intro i
  let ν : Kernel (Q × (I → ℕ → ℕ)) K := (η i).comap (Prod.fst : W → Q) measurable_fst
  exact (phaseChart_meas ν hF (f := fun z => v z i) (p := fun _ => j i)
    measurable_const (mv i)).inter (firstCode_meas ν hF (v := fun z => v z i) (mv i) (mc i))

private theorem chartRel_unique (hF : ∀ n, BM (F n)) (hk : 3 ≤ Fintype.card I)
    {q : Q} (h : AllProper ξ η q) {j : I → ℕ} {a b : I → ℕ → ℕ}
    (ha : ChartRel ξ η F j q a) (hb : ChartRel ξ η F j q b) : a = b := by
  have dich := ha.1.partners hb.1 hk h.1 h.2
  funext i
  apply (ha.2 i).2.unique (hb.2 i).2
  apply phaseChart_unique hF (ha.1.1 i) (ha.1.2.1 i) (hb.1.1 i) (hb.1.2.1 i)
    (ha.2 i).1 (hb.2 i).1
  exact dich.imp (fun h' => h' i) (fun h' => h' i)

omit [IsMarkovKernel ξ] in
private theorem chartRel_exists (hF : ∀ n, BM (F n))
    (dense : ∀ (μ : Measure K) [IsProbabilityMeasure μ] (f : K → ℂ), BM f →
      ∀ ε : ℝ, 0 < ε → ∃ n, (∫ x, ‖f x - F n x‖ ∂μ) < ε)
    {q : Q} (h : AllProper ξ η q) {a : I → K → ℂ} (ha : ExactProduct (ξ q) a) :
    ∃ j c, ChartRel ξ η F j q c ∧
      ∀ i, ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ᵐ x ∂η i q, a i x = z * decode F (c i) x := by
  choose j z uz chart using fun i =>
    phaseChart_exists hF (dense (η i q)) (ha.1 i) (ha.2.1 i)
  let w (i : I) := fun x => z i * a i x
  have mw i : Measurable (w i) := measurable_const.mul (ha.1 i)
  have uw i x : ‖w i x‖ = 1 := by simp only [w,norm_mul,uz,ha.2.1,one_mul]
  have bw (i) : BM (w i) := ⟨mw i,1,zero_le_one,fun x => (uw i x).le⟩
  choose c hc using fun i => firstCode_exists (dense (η i q) (w i) (bw i))
  have eq i : decode F (c i) =ᵐ[η i q] w i :=
    decode_eq hF (mw i) (uw i) (fun n => (hc i n).1)
  refine ⟨j,c,⟨?_,?_⟩,?_⟩
  · obtain ⟨b,ub,hb⟩ := ha.2.2
    refine ⟨fun i => (decode_meas hF).comp (measurable_const.prodMk measurable_id),
      fun i => decode_unit _ _,(∏ i, z i) * b,by simp [norm_mul,norm_prod,uz,ub],?_⟩
    have all i : ∀ᵐ y ∂ξ q, decode F (c i) (y i) = w i (y i) :=
      (h.1 i).quasiMeasurePreserving.ae_eq_comp (eq i)
    filter_upwards [ae_all_iff.mpr all,hb] with y hy hby
    simp only [hy,w,prod_mul_distrib,hby]
  · intro i
    refine ⟨?_,(hc i).congr (eq i).symm⟩
    have e₁ : (∫ x, ‖decode F (c i) x - F (j i) x‖ ∂η i q) =
        ∫ x, ‖w i x - F (j i) x‖ ∂η i q := by
      apply integral_congr_ae
      filter_upwards [eq i] with x hx
      rw [hx]
    have e₂ : (∫ x, ⟪F (j i) x,decode F (c i) x⟫_ℂ ∂η i q) =
        ∫ x, ⟪F (j i) x,w i x⟫_ℂ ∂η i q := by
      apply integral_congr_ae
      filter_upwards [eq i] with x hx
      rw [hx]
    unfold PhaseChart
    rw [e₁,e₂]
    exact chart i
  · intro i
    refine ⟨(z i)⁻¹,by simp [uz],?_⟩
    filter_upwards [eq i] with x hx
    have nz : z i ≠ 0 := norm_ne_zero_iff.mp (by rw [uz]; norm_num)
    rw [hx]
    exact (inv_mul_cancel_left₀ nz _).symm

theorem charts [StandardBorelSpace K] [StandardBorelSpace Q]
    (hk : 3 ≤ Fintype.card I) (reg : ∀ᵐ q ∂π, AllProper ξ η q) :
    ∃ (F : ℕ → K → ℂ) (c : (I → ℕ) → Q → I → ℕ → ℕ) (E : (I → ℕ) → Set Q),
      (∀ n, BM (F n)) ∧ (∀ j, Measurable (c j)) ∧ (∀ j, MeasurableSet (E j)) ∧
      (∀ j q, q ∈ E j → ChartRel ξ η F j q (c j q)) ∧
      ∀ᵐ q ∂π, ∀ a, ExactProduct (ξ q) a → ∃ j, q ∈ E j ∧
        ∀ i, LineEq (η i q) (a i) (decode F (c j q i)) := by
  obtain ⟨F,hF,dense⟩ := exists_dense_tests K
  obtain ⟨c,mc,sel⟩ := ae_select_unique (ChartRel ξ η F) (chartRel_meas hF)
    (reg.mono fun _ h _ _ _ => chartRel_unique hF hk h)
  let E j := {q | ChartRel ξ η F j q (c j q)}
  refine ⟨F,c,E,hF,mc,fun j => (measurable_id.prodMk (mc j)) (chartRel_meas hF j),
    fun _ _ h => h,?_⟩
  filter_upwards [reg,sel] with q hq sq
  intro a ha
  obtain ⟨n,b,hb,rel⟩ := chartRel_exists hF dense hq ha
  refine ⟨n,?_,?_⟩
  · change ChartRel ξ η F n q (c n q)
    rwa [sq n b hb]
  · rw [sq n b hb]
    exact rel

end Dynamics.JointRotation.Join.LocalChart
