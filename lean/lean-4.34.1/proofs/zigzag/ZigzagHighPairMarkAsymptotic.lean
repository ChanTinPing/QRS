module

public import ZigzagHighMarkAlgebra
@[expose] public section

/-! Uniform high-side expansion of the actual top-class mark factor,
and equation (6) in the bounded coincidence range. -/
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

set_option maxHeartbeats 750000 in
theorem highPairMarkRatio_expansion_window {u x k b : ℕ → ℕ} {δ : ℝ}
    (hu : Tendsto u atTop atTop) (hx : OrderAt u (fun i => (x i:ℝ)) 1)
    (hb : OrderAt u (fun i => (b i:ℝ)) 0) (hbig : ∀ᶠ i in atTop, 2 ≤ b i)
    (hβ : OrderAt u (fun i => topTilt (x i) (k i) (b i)) (-δ))
    (phase : 1/3 < δ) {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ i in atTop, ∀ P Q : Finset (Finset (Fin (x i))),
      (P : Set (Finset (Fin (x i)))).PairwiseDisjoint id →
      (Q : Set (Finset (Fin (x i)))).PairwiseDisjoint id →
      P.card = k i → Q.card = k i → 0 < k i → (∀ U ∈ P ∪ Q, U.card = b i) →
      let β := topTilt (x i) (k i) (b i)
      let s := actualMarkMean (x i) (k i) (b i)
      |log (highPairMarkRatio (P ∪ Q) (k i) (b i))-(highMarkLeading P Q (k i) (b i)+
        (β^2+2*s*β*b i-2*β^2*b i)*((P ∩ Q).card:ℝ))| ≤ ε := by
  let β (i : ℕ) := topTilt (x i) (k i) (b i)
  let a (i : ℕ) := β i*(1+4*(b i:ℝ)^2)
  let c (i : ℕ) := 32*β i*(b i:ℝ)^2
  let K (y : ℝ) (p : 0 < y) := OrderAt.fixed hu p
  have ha : OrderAt u a (-δ) := by
    have h := hβ.mul ((K 1 zero_lt_one).add ((K 4 (by norm_num)).mul (hb.nat 2)) hu)
    simpa only [a,β,zero_add,mul_zero,max_self,add_zero] using h
  have hc : OrderAt u c (-δ) := by
    simpa only [c,β,zero_add,mul_zero,add_zero] using ((K 32 (by norm_num)).mul hβ).mul (hb.nat 2)
  have hs := ha.smaller (K (1/2) (by norm_num)) hu (by linarith)
  have hb0 := hc.smaller (K 1 zero_lt_one) hu (by linarith)
  have e₈ : 0 < ε/8 := by positivity
  have t₁ := ((K 8 (by norm_num)).mul (hx.mul (ha.nat 3))).zero hu (by norm_num; linarith)
  have t₂ := ((K 4 (by norm_num)).mul (hx.mul (hc.nat 3))).zero hu (by norm_num; linarith)
  have t₃ := ((K 4 (by norm_num)).mul (hx.mul (hβ.nat 3))).zero hu (by norm_num; linarith)
  filter_upwards [hbig,hx.pos, hβ.pos,hs,hb0,
    t₁.eventually (gt_mem_nhds e₈),t₂.eventually (gt_mem_nhds e₈),t₃.eventually (gt_mem_nhds e₈),
    actualHighMarkIntegral_window hu hx hb hβ phase e₈,
    actualHighMarkIntegral_window hu hx hb hβ phase (show (0:ℝ) < 1/2 by norm_num)] with
    i hb' xp βp as cs e₁ e₂ e₃ w1 w2 P Q pd qd ps qs kp size
  let A := P ∪ Q
  let S := topPoissonMean (x i) (k i) (b i)
  let s := actualMarkMean (x i) (k i) (b i)
  let ρ := actualMarkCross (x i) (k i) (b i)
  let j := (P ∩ Q).card
  let N := (2*k i-j:ℕ)
  let D := ((topVertices P ∩ topVertices Q).card-b i*j:ℕ)
  let I := highMarkIntegral A (b i) (β i) s ρ
  let M := highMarkMainFactor A (b i) (β i) s
  let r := log (highPairMarkRatio A (k i) (b i))
  let T := (3/2:ℝ)*(x i)*s^2-2*s*(β i)*(b i*N)+(β i)^2*((b i*N:ℝ)+2*D)
  let c₀ := -((β i)^2)*(A.card:ℝ)*((b i:ℝ)+1)
  let c₁ := 2*S+β i*S
  let L := log (∏ v : Fin (x i), localPartitionFactor (4*b i) (s-β i*vertexOccupancy A v) s)
  have hxp : 0 < x i := by exact_mod_cast xp
  have bpos : 0 < b i := by omega
  have xs := highMark_partition_size pd ps (fun U hu => size U (mem_union_left _ hu))
  have xb : b i ≤ x i := (Nat.le_mul_of_pos_right _ kp).trans xs
  have kx : k i ≤ x i := (Nat.le_mul_of_pos_left _ bpos).trans xs
  have cA : (A.card:ℝ) ≤ 2*(x i:ℝ) := by
    exact_mod_cast (card_union_le P Q).trans (by rw [ps,qs]; omega)
  have an : 0 ≤ a i := by unfold a; positivity
  have bn : β i ≤ 1/2 := (le_mul_of_one_le_right βp.le (by linarith [sq_nonneg (b i:ℝ)])).trans as.le
  have Sβ : S = β i*k i := by unfold S β topTilt; rw [div_mul_cancel₀ _ (by exact_mod_cast kp.ne')]
  have tagError : |r-(S-2*β i*A.card+log I-2*k i*log (1-β i))| ≤ ε/8 := by
    have e := highPairMark_log_error A hb' xb kp size as.le
    refine e.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left cA
      (show (0:ℝ) ≤ 4 by norm_num)) (pow_nonneg an 3)).trans ?_)
    refine (le_of_eq ?_).trans e₁.le
    ring
  have logM : log M = c₀+L := by
    unfold M highMarkMainFactor c₀ L
    rw [log_mul (exp_pos _).ne' (prod_pos (fun v _ => localPartitionFactor_pos (by positivity) _ _)).ne',log_exp]
  have localError : |L-T| ≤ ε/8 := by
    have h := actualLocalMarks_error P Q hxp kp bpos pd qd ps qs size cs.le
    dsimp only at h
    rw [← localPartitionFactor_joint (x:=x i) (4*b i) (fun v => s-β i*vertexOccupancy A v) s] at h
    exact h.trans (by simpa only [c, mul_assoc] using e₂.le)
  have Ip : 0 < I := highMarkMean_exp_pos bpos _
  have Mp : 0 < M := mul_pos (exp_pos _) (prod_pos (fun v _ => localPartitionFactor_pos (by positivity) _ _))
  have intError : |log I-log M| ≤ ε/4 := by
    have h := log_near_one_abs_le (w2 P Q pd qd ps kp size)
    change |log (I/M)| ≤ 2*|I/M-1| at h
    rw [log_div Ip.ne' Mp.ne'] at h
    exact h.trans ((mul_le_mul_of_nonneg_left (w1 P Q pd qd ps kp size) (by norm_num)).trans_eq (by ring))
  have baseError : |-(2*(k i:ℝ))*log (1-β i)-c₁| ≤ ε/8 := by
    unfold c₁
    rw [Sβ,show -(2*(k i:ℝ))*log (1-β i)-(2*(β i*k i)+β i*(β i*k i)) =
      -(2*(k i:ℝ))*(log (1-β i)+β i+(β i)^2/2) by ring,abs_mul,abs_neg,abs_of_nonneg (by positivity : 0 ≤ 2*(k i:ℝ))]
    refine (mul_le_mul_of_nonneg_left (log_one_sub_quadratic_error βp.le bn) (by positivity)).trans ?_
    have kc : (k i:ℝ) ≤ x i := by exact_mod_cast kx
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left kc (show (0:ℝ) ≤ 2 by norm_num))
      (by positivity)).trans ?_
    exact (le_of_eq (by ring)).trans e₃.le
  have cardN : A.card = N := by
    have h := card_union_add_card_inter P Q
    rw [ps,qs] at h
    unfold A N j
    omega
  let m := highMarkLeading P Q (k i) (b i)+((β i)^2+2*s*β i*b i-2*(β i)^2*b i)*j
  have algebra : S-2*β i*A.card+T+c₀+c₁ = m := by
    have h : S-2*β i*N+T-(β i)^2*(A.card:ℝ)*((b i:ℝ)+1)+c₁ =
        highMarkLeading P Q (k i) (b i)+((β i)^2+2*s*β i*b i-2*(β i)^2*b i)*j :=
      highMark_local_algebra P Q hxp kp pd ps qs size
    rw [cardN]
    simpa only [m,c₀,neg_mul,← sub_eq_add_neg] using h
  have eq : r-m =
      (r-(S-2*β i*A.card+log I-2*k i*log (1-β i)))+
      (log I-log M)+(L-T)+ (-(2*(k i:ℝ))*log (1-β i)-c₁) := by rw [logM,← algebra]; ring
  change |r-m| ≤ ε
  rw [eq]
  have h := (abs_add_le ..).trans (add_le_add
    ((abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add tagError intError)) localError))
    baseError)
  exact h.trans (by linarith only [ep])

theorem highPairMarkRatio_sparse_window {u x k b : ℕ → ℕ} {δ : ℝ}
    (hu : Tendsto u atTop atTop) (hx : OrderAt u (fun i => (x i:ℝ)) 1)
    (hb : OrderAt u (fun i => (b i:ℝ)) 0) (hbig : ∀ᶠ i in atTop, 2 ≤ b i)
    (hβ : OrderAt u (fun i => topTilt (x i) (k i) (b i)) (-δ))
    (phase : 1/3 < δ) {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ i in atTop, ∀ P Q : Finset (Finset (Fin (x i))),
      (P : Set (Finset (Fin (x i)))).PairwiseDisjoint id →
      (Q : Set (Finset (Fin (x i)))).PairwiseDisjoint id →
      P.card = k i → Q.card = k i → 0 < k i → (∀ U ∈ P ∪ Q, U.card = b i) →
      ((P ∩ Q).card:ℝ) ≤ 10*topPoissonMean (x i) (k i) (b i) →
      |log (highPairMarkRatio (P ∪ Q) (k i) (b i))-highMarkLeading P Q (k i) (b i)| ≤ ε := by
  have p : 0 < ε/2 := by positivity
  have t := ((OrderAt.fixed hu (by norm_num : (0:ℝ)<50)).mul (hx.mul (hβ.nat 3))).zero hu (by norm_num; linarith)
  filter_upwards [hbig,hx.pos,t.eventually (gt_mem_nhds p),highPairMarkRatio_expansion_window hu hx hb hbig hβ phase p] with
    i hb' xp e h P Q pd qd ps qs kp size jsmall
  let β := topTilt (x i) (k i) (b i)
  let s := actualMarkMean (x i) (k i) (b i)
  let m := (β^2+2*s*β*b i-2*β^2*b i)*((P ∩ Q).card:ℝ)
  let lead := highMarkLeading P Q (k i) (b i)
  let r := log (highPairMarkRatio (P ∪ Q) (k i) (b i))
  have hm : |m| ≤ ε/2 := by
    have h := highMark_local_algebra_error P Q (by omega) (by exact_mod_cast xp) kp pd ps size jsmall
    refine h.trans ?_
    simpa only [mul_assoc] using e.le
  change |r-lead| ≤ ε
  rw [show r-lead = (r-(lead+m))+m by ring]
  exact (abs_add_le ..).trans ((add_le_add (h P Q pd qd ps qs kp size) hm).trans_eq (by ring))

end Response.Zigzag.Replica.FibreRepair
