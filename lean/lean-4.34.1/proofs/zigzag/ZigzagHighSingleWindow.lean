module

public import ZigzagHighSingleGraph
@[expose] public section

/-! The high graph pair denominator is the actual individually
integrated single mean to uniform relative accuracy. -/
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue

private theorem singleIntegratedMean_swap {x b k : ℕ} (P : Finset (Block x)) (T : ℝ) :
    finiteMean (integratedHighWeight (b:=b) (k:=k) P T) =
    markMean (singleVertexMarkMass (4*b)) (fun a =>
      finiteMean (fun G => (highMarkedTerm (b:=b) k P T (fun v => (a v,a v)) true).weight (fun U => inside U.val) G)) := by
  unfold finiteMean integratedHighWeight markMean
  simp only [mul_div_assoc,mul_sum,sum_div]
  rw [sum_comm]

theorem highIntegratedSingle_bounds {x b k : ℕ} (P : Finset (Block x)) (T ε : ℝ) (hb : 0 < b)
    (pd : (P : Set (Block x)).PairwiseDisjoint id) (top : (topBlocks P b).card = k)
    (H : ∀ a : Fin x → Bool,
      let E := -((internal P).card:ℝ)*log 2-T*(internal P).card/2+((ER.pairs x).card:ℝ)*T^2/8
      let F := ∏ D ∈ topBlocks P b, (1-highTagProb b (topTilt x k b) (fun v => (a v,a v)) true D)
      let M := finiteMean (fun G => (highMarkedTerm (b:=b) k P T (fun v => (a v,a v)) true).weight (fun U => inside U.val) G)
      exp (E-ε)*F ≤ M ∧ M ≤ exp (E+ε)*F) :
    let E := -((internal P).card:ℝ)*log 2-T*(internal P).card/2+((ER.pairs x).card:ℝ)*T^2/8
    let M := finiteMean (integratedHighWeight (b:=b) (k:=k) P T)
    exp (E-ε)*(1-topTilt x k b)^k ≤ M ∧ M ≤ exp (E+ε)*(1-topTilt x k b)^k := by
  intro E M
  let β := topTilt x k b
  let F (a : Fin x → Bool) := ∏ D ∈ topBlocks P b, (1-highTagProb b β (fun v => (a v,a v)) true D)
  have r : 0 < (4:ℝ)*b := by exact_mod_cast (show 0 < 4*b by omega)
  have D : ((topBlocks P b : Finset (Block x)) : Set (Block x)).PairwiseDisjoint id :=
    fun D hD E hE ne => pd (mem_filter.mp hD).1 (mem_filter.mp hE).1 ne
  have mass : markMean (singleVertexMarkMass (4*b)) F = (1-β)^k := by
    have e := singleMark_block_product r (topBlocks P b) D (1-β) (-β)
    rw [top] at e
    convert e using 1
    unfold F markMean
    refine sum_congr rfl fun a _ => congrArg (singleVertexMarkMass (4*b) a*·) ?_
    refine prod_congr rfl fun U _ => ?_
    unfold highTagProb markSide
    simp only [ite_true]
    ring
  have mass' (c : ℝ) : markMean (singleVertexMarkMass (4*b)) (fun a => c*F a) = c*(1-β)^k := by
    conv_rhs => rw [← mass]
    unfold markMean
    simp_rw [mul_left_comm (singleVertexMarkMass _ _) c,← mul_sum]
  have nn (a : Fin x → Bool) : 0 ≤ singleVertexMarkMass (4*b) a :=
    prod_nonneg fun v _ => (vertexMarkMass_pos r (a v)).le
  change exp (E-ε)*(1-β)^k ≤ M ∧ M ≤ exp (E+ε)*(1-β)^k
  rw [← mass' (exp (E-ε)),← mass' (exp (E+ε))]
  unfold M
  rw [singleIntegratedMean_swap]
  unfold markMean
  exact ⟨sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (H a).1 (nn a),
    sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (H a).2 (nn a)⟩

set_option maxHeartbeats 950000 in
theorem highIntegratedSingle_window {x k b : ℕ → ℕ} {δ ε : ℝ} (h : Peak x b (1+δ))
    (hk : OrderAt x (fun i => (k i:ℝ)) 1) {Θ : ℕ → ℝ} (hΘ : OrderAt x Θ (-1))
    (δp : 1/3 < δ) (ep : 0 < ε) :
    ∀ᶠ i in atTop, ∀ (P : Finset (Block (x i))) (T : ℝ),
      (P : Set (Block (x i))).PairwiseDisjoint id → (∀ D ∈ P, D.card ≤ b i) →
      (topBlocks P (b i)).card = k i → |T| ≤ Θ i →
      let E := -((internal P).card:ℝ)*log 2-T*(internal P).card/2+((ER.pairs (x i)).card:ℝ)*T^2/8
      let M := finiteMean (integratedHighWeight (b:=b i) (k:=k i) P T)
      exp (E-ε)*(1-topTilt (x i) (k i) (b i))^(k i) ≤ M ∧
        M ≤ exp (E+ε)*(1-topTilt (x i) (k i) (b i))^(k i) := by
  let β i := topTilt (x i) (k i) (b i)
  let z i := β i*(1+4*(b i:ℝ)^2)
  let edge i := 2*expected (x i) (b i)*z i*((b i:ℝ)^2/(x i:ℝ)^2)
  let η i := Θ i+2*edge i
  let X := OrderAt.base h.large
  let K (r : ℝ) (p : 0 < r) := OrderAt.fixed h.large p
  have hz : OrderAt x z (-δ) := by
    have e := (topTilt_order h hk).mul ((K 1 zero_lt_one).add ((K 4 (by norm_num)).mul (h.small.nat 2)) h.large)
    simpa only [z,β,mul_zero,zero_add,max_self,add_zero] using e
  have hE : OrderAt x edge (-1) := by
    have e := (((K 2 (by norm_num)).mul h.amount).mul hz).mul ((h.small.nat 2).div (X.nat 2))
    convert e using 1
    norm_num
  have hη : OrderAt x η (-1) := by
    simpa only [η,zero_add,max_self] using hΘ.add ((K 2 (by norm_num)).mul hE) h.large
  have zs := hz.smaller (K (1/2) (by norm_num)) h.large (by linarith)
  have env := single_taggedGraphMass_window h hz hη (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (show (0:ℝ)<1 by norm_num) ep
  filter_upwards [peak_geometry h,zs,hz.pos,env] with i geom small zp env P T pd pc top Tcap
  obtain ⟨xp,hb,hlt,_,_,_⟩ := geom
  apply highIntegratedSingle_bounds P T ε (by omega) pd top
  intro a
  let A (v : Fin (x i)) := (a v,a v)
  let J := highLabelProb (b i) (β i) A true
  let γ := highLabelPenalty (b i) (β i) A true
  let θ := highSideField T J
  have bb : 0 ≤ β i := by unfold β topTilt topPoissonMean; positivity
  have tag (U : Label (x i) (b i)) : 0 ≤ J U ∧ J U ≤ z i := by
    have e := highTagProb_bounds bb (by omega) (mem_powersetCard.mp U.property).2 A true
    exact ⟨(by positivity : 0 ≤ (3/4:ℝ)*β i).trans e.1,e.2⟩
  have tagG (D : Label (x i) (b i)) : 0 ≤ γ D ∧ 1-exp (-γ D) ≤ z i := by
    have p : 0 < 1-J D := by linarith only [(tag D).2,small]
    have q : 1-J D ≤ 1 := by linarith only [(tag D).1]
    change 0 ≤ -log (1-J D) ∧ 1-exp (-(-log (1-J D))) ≤ z i
    rw [neg_neg,exp_log p,sub_sub_cancel]
    exact ⟨neg_nonneg.mpr (log_nonpos p.le q),(tag D).2⟩
  have xR : 0 < (x i:ℝ) := by exact_mod_cast xp
  have x1 : (2:ℝ) ≤ x i := by exact_mod_cast (show 2 ≤ x i by omega)
  have frac : (b i:ℝ)*((b i:ℝ)-1)/((x i:ℝ)*((x i:ℝ)-1)) ≤ 2*(b i:ℝ)^2/(x i:ℝ)^2 := by
    have d : 0 < (x i:ℝ)*((x i:ℝ)-1) := mul_pos xR (by linarith)
    apply (div_le_div_iff₀ d (sq_pos_of_pos xR)).mpr
    have m := mul_nonneg (show 0 ≤ (x i:ℝ)-2 by linarith) (mul_nonneg (sq_nonneg (b i:ℝ)) xR.le)
    have m' := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (b i)) (sq_nonneg (x i:ℝ))
    nlinarith only [m,m']
  have Jcap (e : Fin (x i) × Fin (x i)) (he : e ∈ ER.pairs (x i)) : |fairEdgeIntensity J e| ≤ edge i := by
    refine (fairEdgeIntensity_bound J (Z:=z i) (fun U => ?_) he (by omega) hlt.le).trans ?_
    · rw [abs_of_nonneg (tag U).1]
      exact (tag U).2
    exact (mul_le_mul_of_nonneg_left frac (mul_nonneg zp.le (by unfold expected; positivity))).trans_eq
      (by unfold edge; ring)
  have field (e : Fin (x i) × Fin (x i)) (he : e ∈ ER.pairs (x i)) : |θ e| ≤ η i := by
    unfold θ highSideField η
    refine (abs_sub ..).trans ?_
    rw [abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
    exact add_le_add Tcap (mul_le_mul_of_nonneg_left (Jcap e he) (by norm_num))
  obtain ⟨L,U⟩ := highSingleGraphMass_mark_bound P T A pd pc (by omega) small.le ε
    (env P pd pc (by simpa only [one_mul] using internal_card_bound pd pc) (b i) (by simp)
      (internal_degree_bound pd pc) θ γ field tagG)
  exact ⟨L,U⟩

end Response.Zigzag.Replica.FibreRepair
