module

public import ZigzagLowSingleApprox
@[expose] public section

/-! The actual lower single mean in the product law, including the
squared-weight case used by the cutoff. -/
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue

theorem lowSingleField_le {x k b f : ℕ} (hx : 2 ≤ x) (hb : 1 ≤ b)
    (fk : (f:ℝ) ≤ (x:ℝ)*b) (kx : k ≤ x) {v : ℝ} (vp : 0 < v) :
    |lowSingleField x k b f v| ≤ 16*v*((b:ℝ)^2/(x:ℝ)) := by
  have xp : 0 < (x:ℝ) := by exact_mod_cast (show 0 < x by omega)
  have b1 : (1:ℝ) ≤ b := by exact_mod_cast hb
  let N := ((ER.pairs x).card:ℝ)
  have n : (x:ℝ)^2/4 ≤ N := pair_count_lower hx
  have np : 0 < N := (by positivity : 0 < (x:ℝ)^2/4).trans_le n
  have q : (b.choose 2:ℝ) ≤ (b:ℝ)^2 := by exact_mod_cast Nat.choose_le_pow b 2
  have be : ((b:ℝ) ≤ (b:ℝ)^2) := by nlinarith only [mul_nonneg (sub_nonneg.mpr b1) (Nat.cast_nonneg (α:=ℝ) b)]
  have fb : 2*(f:ℝ)/N ≤ 8*(b:ℝ)^2/x := by
    calc
      _ ≤ 2*((x:ℝ)*b)/N := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left fk (by norm_num)) np.le
      _ ≤ 2*((x:ℝ)*b)/((x:ℝ)^2/4) := div_le_div_of_nonneg_left (by positivity) (by positivity) n
      _ = 8*(b:ℝ)/x := by field_simp; norm_num
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left be (by norm_num)) xp.le
  have kb : 2*(k:ℝ)*(b.choose 2:ℝ)/N ≤ 8*(b:ℝ)^2/x := by
    have m := mul_le_mul (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr kx : (k:ℝ) ≤ x) (by norm_num : (0:ℝ) ≤ 2))
      q (Nat.cast_nonneg _) (by positivity)
    refine (div_le_div_of_nonneg_right m np.le).trans
      ((div_le_div_of_nonneg_left (by positivity) (by positivity : 0 < (x:ℝ)^2/4) n).trans_eq ?_)
    field_simp
    ring
  unfold lowSingleField
  rw [abs_mul,abs_of_nonneg vp.le]
  calc
    _ ≤ v*(|2*(f:ℝ)/N| + |2*(k:ℝ)*(b.choose 2:ℝ)/N|) := mul_le_mul_of_nonneg_left (abs_sub ..) vp.le
    _ ≤ v*(8*(b:ℝ)^2/x+8*(b:ℝ)^2/x) := by
      rw [abs_of_nonneg (by positivity : 0 ≤ 2*(f:ℝ)/N),abs_of_nonneg (by positivity : 0 ≤ 2*(k:ℝ)*(b.choose 2:ℝ)/N)]
      exact mul_le_mul_of_nonneg_left (add_le_add fb kb) vp.le
    _ = _ := by ring

set_option maxHeartbeats 1100000 in
theorem lowSingleWindow {x k b : ℕ → ℕ} {a v ε : ℝ}
    (h : Peak x b a) (hk : OrderAt x (fun i => (k i:ℝ)) 1)
    (ha : 3/2 < a) (vp : 0 < v) (ep : 0 < ε) :
    ∀ᶠ i in atTop, ∀ P : Finset (Block (x i)),
      (P : Set (Block (x i))).PairwiseDisjoint id → (∀ D ∈ P, D.card ≤ b i) → (topBlocks P (b i)).card = k i →
      let f := (internal P).card
      let θ := lowSingleField (x i) (k i) (b i) f v
      let γ := v*topTilt (x i) (k i) (b i)
      let A := lowSingleLeading (x i) (k i) (b i) f v
      |log (lowSingleGraphMass (k:=k i) (b:=b i) P v)-A| ≤ ε ∧
      |taggedEffectiveExponent (internal P) (fun _ => θ) (fun _ : Label (x i) (b i) => γ)+
        γ*expected (x i) (b i)-A| ≤ ε ∧
      (f:ℝ)*|lowSingleContact (x i) (k i) (b i) v| ≤ ε := by
  let β i := topTilt (x i) (k i) (b i)
  let X := OrderAt.base h.large
  let W (c : ℝ) (p : 0 < c) := OrderAt.fixed h.large p
  have hS : OrderAt x (fun i => topPoissonMean (x i) (k i) (b i)) (2-a) := by
    have e := (hk.nat 2).div h.amount
    norm_num at e
    exact e.cong (Eventually.of_forall fun i => (topPoissonMean_expected (x i) (k i) (b i)).symm)
  have hβ : OrderAt x β (1-a) := by
    simpa only [β,topTilt,show 2-a-1 = 1-a by ring] using hS.div hk
  have bzero := hβ.zero h.large (by linarith)
  have bsmall := hβ.smaller (W 1 zero_lt_one) h.large (by linarith)
  obtain ⟨C,Cp,ex⟩ := exp_quadratic_error
  let Z i := v*β i
  let E i := 16*v*((b i:ℝ)^2/(x i:ℝ))
  let M i := expected (x i) (b i)
  let H i := 4*(v^2/2+C*v^3)*(β i)^2*M i*(b i:ℝ)^2/(x i:ℝ)^2
  let R i := C*(v*β i)^3*M i
  let S i := (1+|v-1|)*((x i:ℝ)*b i)*H i
  let T i := (x i:ℝ)^2*(H i)^2/4
  have hZ : OrderAt x Z (1-a) := by simpa only [Z,zero_add] using (W v vp).mul hβ
  have hE : OrderAt x E (-1) := by
    simpa only [E,mul_zero,zero_sub,zero_add] using (W (16*v) (by positivity)).mul ((h.small.nat 2).div X)
  have hH : OrderAt x H (-a) := by
    convert ((((W (4*(v^2/2+C*v^3)) (by positivity)).mul (hβ.nat 2)).mul h.amount).mul (h.small.nat 2)).div (X.nat 2) using 1
    norm_num
    ring
  have hR : OrderAt x R (3-2*a) := by
    convert ((W C Cp).mul (hZ.nat 3)).mul h.amount using 1
    norm_num
    ring
  have hSS : OrderAt x S (1-a) := by
    simpa only [S,add_zero,zero_add,sub_eq_add_neg] using ((W (1+|v-1|) (by positivity)).mul (X.mul h.small)).mul hH
  have hT : OrderAt x T (2-2*a) := by
    convert ((X.nat 2).mul (hH.nat 2)).div (W 4 (by norm_num)) using 1
    norm_num
    ring
  have vzero : Tendsto (fun i => -(v*β i)) atTop (𝓝 0) := by
    simpa only [mul_zero,neg_zero] using (bzero.const_mul v).neg
  have ex' := vzero.eventually ex
  have small := ((hR.add hSS h.large).add hT h.large).zero h.large
    (max_lt (max_lt (by linarith) (by linarith)) (by linarith))
  have env := single_taggedGraphMass_window h hZ hE (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (show (0:ℝ)<1 by norm_num) (show 0 < ε/2 by positivity)
  filter_upwards [peak_geometry h,hk.pos,hβ.pos,bsmall,ex',small.eventually (gt_mem_nhds (show 0 < ε/2 by positivity)),env] with
    i geo kp bp bsmall re small env P pd pc top
  obtain ⟨xp,hb,hlt,_,_,_⟩ := geo
  have kp' : 0 < k i := by exact_mod_cast kp
  have kx := (Nat.le_mul_of_pos_left _ (by omega : 0 < b i)).trans
    (highMark_partition_size (fun _ hD _ hE ne => pd (mem_filter.mp hD).1 (mem_filter.mp hE).1 ne) top
      (fun _ hD => (mem_filter.mp hD).2))
  let f := (internal P).card
  let θ := lowSingleField (x i) (k i) (b i) f v
  let γ := v*β i
  let A := taggedGraphMass (internal P) (fun _ => θ) univ (fun _ : Label (x i) (b i) => γ)
  have fbd : (f:ℝ) ≤ (x i:ℝ)*b i := internal_card_bound pd pc
  have θbd : |θ| ≤ E i := lowSingleField_le (by omega) (by omega) fbd kx vp
  have γn : 0 ≤ γ := by unfold γ; positivity
  have γt : 1-exp (-γ) ≤ Z i := by
    have e := add_one_le_exp (-γ)
    change _ ≤ γ
    linarith
  have a₁ := env P pd pc (by simpa only [one_mul] using fbd) (b i) (by simp) (internal_degree_bound pd pc)
    (fun _ => θ) (fun _ => γ) (fun _ _ => θbd) (fun _ => ⟨γn,γt⟩)
  have Ap : 0 < A := by
    let empty : Graph (x i) := ⟨∅,mem_powerset.mpr (empty_subset _)⟩
    have term : 0 < fieldTerm (internal P) (fun _ => θ) empty*tagPenalty
        (univ : Finset (Label (x i) (b i))) (fun U => inside U.val) (fun _ => γ) empty := by
      unfold empty fieldTerm Zigzag.miss tagPenalty
      simp only [disjoint_empty_left,ite_true,one_mul]
      positivity
    have s := term.trans_le (single_le_sum (f:=fun G : Graph (x i) => fieldTerm (internal P) (fun _ => θ) G*
      tagPenalty (univ : Finset (Label (x i) (b i))) (fun U => inside U.val) (fun _ => γ) G)
      (fun G _ => by unfold fieldTerm Zigzag.miss tagPenalty; positivity) (mem_univ empty))
    unfold A taggedGraphMass
    positivity
  have re' : |exp (-(v*β i))-(1+(-(v*β i))+(v*β i)^2/2)| ≤ C*(v*β i)^3 := by
    rw [neg_sq,abs_neg,abs_of_nonneg (mul_nonneg vp.le bp.le)] at re
    exact re
  have a₂ := lowSingle_effective_error P (by omega : 2 ≤ b i) hlt.le kp' vp.le Cp.le pd pc top bsmall.le re'
  change |taggedEffectiveExponent (internal P) (fun _ => θ) (fun _ : Label (x i) (b i) => γ)+γ*M i-
    lowSingleLeading (x i) (k i) (b i) f v| ≤ R i+|v-1| *((x i:ℝ)*b i)*H i+T i at a₂
  have err : R i+|v-1| *((x i:ℝ)*b i)*H i+T i ≤ ε/2 := by
    have h : 0 ≤ ((x i:ℝ)*b i)*H i := by unfold H M expected; positivity
    change R i+S i+T i < ε/2 at small
    unfold S at small
    nlinarith only [h,small]
  have contact := lowSingleContact_abs (by omega : 2 ≤ b i) hlt.le kp' vp.le Cp.le bsmall.le re'
  change |lowSingleContact (x i) (k i) (b i) v| ≤ H i at contact
  have eH : (f:ℝ)*|lowSingleContact (x i) (k i) (b i) v| ≤ ε := by
    have e := mul_le_mul fbd contact (abs_nonneg _) (by positivity)
    have Rn : 0 ≤ R i := by unfold R M expected; positivity
    have Tn : 0 ≤ T i := by unfold T; positivity
    have q : 0 ≤ |v-1| * ((x i:ℝ)*b i)*H i := by unfold H M expected; positivity
    unfold S at small
    nlinarith only [e,Rn,Tn,q,small,ep]
  refine ⟨?_,a₂.trans (err.trans (by linarith)),eH⟩
  change |log (exp (γ*M i)*A)-lowSingleLeading (x i) (k i) (b i) f v| ≤ ε
  rw [log_mul (exp_pos _).ne' Ap.ne',log_exp]
  have eq : γ*M i+log A-lowSingleLeading (x i) (k i) (b i) f v =
    (log A-taggedEffectiveExponent (internal P) (fun _ => θ) (fun _ : Label (x i) (b i) => γ))+
    (taggedEffectiveExponent (internal P) (fun _ => θ) (fun _ : Label (x i) (b i) => γ)+γ*M i-
      lowSingleLeading (x i) (k i) (b i) f v) := by ring
  rw [eq]
  exact (abs_add_le ..).trans (by linarith only [a₁,a₂,err])

theorem lowSingleGraphMass_window {x k b : ℕ → ℕ} {a v ε : ℝ}
    (h : Peak x b a) (hk : OrderAt x (fun i => (k i:ℝ)) 1)
    (ha : 3/2 < a) (vp : 0 < v) (ep : 0 < ε) :
    ∀ᶠ i in atTop, ∀ P : Finset (Block (x i)),
      (P : Set (Block (x i))).PairwiseDisjoint id → (∀ D ∈ P, D.card ≤ b i) → (topBlocks P (b i)).card = k i →
      |log (lowSingleGraphMass (k:=k i) (b:=b i) P v)-lowSingleLeading (x i) (k i) (b i) (internal P).card v| ≤ ε := by
  filter_upwards [lowSingleWindow h hk ha vp ep] with i H P dis cap top
  exact (H P dis cap top).1

end Response.Zigzag.Replica.FibreRepair
