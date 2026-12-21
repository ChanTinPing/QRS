module

public import ZigzagHighPlacementTail
@[expose] public section

/-! The large common-top tail of the actual high placement sum. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

theorem tendsto_order_positive {x : ℕ → ℕ} {f : ℕ → ℝ} {a : ℝ}
    (h : OrderAt x f a) (hx : Tendsto x atTop atTop) (ha : 0 < a) : Tendsto f atTop atTop := by
  refine tendsto_atTop.2 (fun c => ?_)
  filter_upwards [(OrderAt.fixed hx (show 0 < |c|+1 by positivity)).smaller h hx ha]
    with i hi using (le_abs_self c).trans (by linarith)

theorem topPoissonMean_order {x k b : ℕ → ℕ} {δ : ℝ}
    (h : Peak x b (1+δ)) (hk : OrderAt x (fun i => (k i:ℝ)) 1) :
    OrderAt x (fun i => topPoissonMean (x i) (k i) (b i)) (1-δ) := by
  have e := (hk.nat 2).div h.amount
  rw [show (2:ℕ)*(1:ℝ)-(1+δ) = 1-δ by push_cast; ring] at e
  exact e.cong (Eventually.of_forall fun i => (topPoissonMean_expected (x i) (k i) (b i)).symm)

theorem sparse_half_room {x b s L : ℕ} (hx : 0 < x) (hb : 4 ≤ b)
    (hs : 4*b*s ≤ x) (hL : 4*b*L ≤ x) : 2*s ≤ x ∧ s < x ∧ 1000*L ≤ 255*(x-s) := by
  have s₂ := (Nat.mul_le_mul_right s (show 2 ≤ 4*b by omega)).trans hs
  have L₁ := (Nat.mul_le_mul_right L (show 8 ≤ 4*b by omega)).trans hL
  exact ⟨s₂,by omega,by omega⟩

set_option maxHeartbeats 950000 in
theorem highSparsePlacement_largeMatch_charged_window {x k b L : ℕ → ℕ} {A : ℕ → Finset ℕ} {δ ε d : ℝ}
    (h : Peak x b (1+δ)) (hk : OrderAt x (fun i => (k i:ℝ)) 1)
    (phase : 1/3 < δ) (hl : δ < 1) (ep : 0 < ε) (dn : 0 ≤ d)
    (support : ∀ᶠ i in atTop, 4*b i*L i ≤ x i ∧ ∀ j ∈ A i,
      j ≤ k i ∧ 4*b i*(b i*j) ≤ x i ∧ 10*topPoissonMean (x i) (k i) (b i) ≤ j) :
    ∀ᶠ i in atTop, ∀ (rows cols : Finset (Finset (Fin (x i)))),
      (∀ D ∈ rows, D.card ≤ b i) → (∀ D ∈ cols, D.card ≤ b i) →
      (rows : Set (Finset (Fin (x i)))).PairwiseDisjoint id →
      (cols : Set (Finset (Fin (x i)))).PairwiseDisjoint id →
      (topBlocks rows (b i)).card = k i → (topBlocks cols (b i)).card = k i →
      ∀ (Ω : ℕ → Finset (Equiv.Perm (univ : Finset (Fin (x i))))),
      (∀ j ∈ A i, ∀ σ ∈ Ω j,
        (topMatches univ (topBlocks rows (b i)) (topBlocks cols (b i)) σ).card = j) →
      (∀ j ∈ A i, ∀ σ ∈ Ω j, cellOccupancy ((remainingCells univ rows cols (b i) σ).filter
        (fun c => 4*b i < 5*(cellVertices c).card)) ≤ L i) →
      exp (-placementEdgeExponent univ rows cols+d*(b i:ℝ)^2) *
        (∑ j ∈ A i, ∑ σ ∈ Ω j, highPlacementWeight univ rows cols (k i) (b i) σ)/((x i).factorial:ℝ) ≤ ε := by
  let S i := topPoissonMean (x i) (k i) (b i)
  let β i := topTilt (x i) (k i) (b i)
  have hS := topPoissonMean_order h hk
  have hβ := topTilt_order h hk
  have βsmall := hβ.smaller (OrderAt.fixed h.large zero_lt_one) h.large (by linarith)
  have bmin : ∀ᶠ i in atTop, 2 ≤ b i := (peak_geometry h).mono (fun _ g => by omega)
  have kp : ∀ᶠ i in atTop, 0 < k i := hk.pos.mono (fun _ e => by exact_mod_cast e)
  have rate := ((OrderAt.fixed h.large (show 0 < chargedResidualConstant+d by unfold chargedResidualConstant; positivity)).mul
    (h.small.nat 2)).smaller hS h.large (by norm_num; linarith)
  have sLarge := tendsto_order_positive hS h.large (by linarith : 0 < 1-δ)
  have tend : Tendsto (fun i => exp (-3*S i)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (sLarge.const_mul_atTop_of_neg (by norm_num : (-3:ℝ)<0))
  have mark := highPairMarkRatio_coarse_window h.large (OrderAt.base h.large) h.small bmin hk hβ phase hl zero_lt_one
  filter_upwards [peak_geometry h,kp,support,βsmall,rate,mark,residualChargedActivity_window h (by linarith),
    tend.eventually (gt_mem_nhds ep)] with i hg kp hs βs rc mg act err rows cols rcap ccap rdis cdis rk ck Ω co large
  let V : Finset (Fin (x i)) := univ
  let B := chargedResidualConstant*(b i:ℝ)^2
  let r := 1/(4*(b i:ℝ))
  let q := topCoincidenceFactor (x i) (k i) (b i)
  obtain ⟨xp,hb,hlt,_,_,_⟩ := hg
  have xV : V.card = x i := by simp [V]
  have bR : 0 < (b i:ℝ) := by exact_mod_cast (show 0 < b i by omega)
  have r' : exp (1+(b i:ℝ)*r) ≤ 4 := by
    have e : (b i:ℝ)*r = 1/4 := by unfold r; field_simp [bR.ne']
    rw [e,← le_log_iff_exp_le (by norm_num : (0:ℝ)<4),show (4:ℝ)=2^2 by norm_num,log_pow]
    push_cast
    linarith [Real.log_two_gt_d9]
  have Q := topCoincidence_tail (A i) xp kp hlt.le r' (fun j hj => by
    obtain ⟨jk,sj,jc⟩ := hs.2 j hj
    have room := sparse_half_room xp hb sj hs.1
    refine ⟨room.1,jk,?_,jc⟩
    change ((b i*j:ℕ):ℝ) ≤ (x i:ℝ)*(1/(4*(b i:ℝ)))
    rw [mul_one_div]
    apply (le_div_iff₀ (by positivity)).mpr
    rw [mul_comm]
    exact_mod_cast sj)
  have point (j) (hj : j ∈ A i) :
      exp (-placementEdgeExponent V rows cols)*(∑ σ ∈ Ω j, highPlacementWeight V rows cols (k i) (b i) σ)/((x i).factorial:ℝ) ≤
        exp (2*S i+B)*q j := by
    obtain ⟨jk,sj,jc⟩ := hs.2 j hj
    have room := sparse_half_room xp hb sj hs.1
    have e := highPlacementWeight_tail_le (by omega : 2 ≤ b i) room.2.1 room.2.2 rows cols rcap ccap rdis cdis rk ck
      (Ω j) (co j hj) (large j hj) (fun _ _ => Nat.zero_le _) (m:=2*S i) (B:=B)
    refine (e (fun σ hσ => ?_) ?_).trans_eq ?_
    · let P := topBlocks rows (b i)
      let Q := Slots.rename σ.symm (topBlocks cols (b i))
      have Pr : (P : Set (Finset (Fin (x i)))).PairwiseDisjoint id :=
        fun D hD E hE neq => rdis (mem_filter.mp hD).1 (mem_filter.mp hE).1 neq
      have Cr : ((topBlocks cols (b i) : Finset (Finset (Fin (x i)))) : Set (Finset (Fin (x i)))).PairwiseDisjoint id :=
        fun D hD E hE neq => cdis (mem_filter.mp hD).1 (mem_filter.mp hE).1 neq
      have Qr := rename_pairwiseDisjoint V _ σ.symm Cr
      have qk : Q.card = k i := (rename_card V _ σ.symm).trans ck
      have sz : ∀ D ∈ P ∪ Q, D.card = b i := fun D hD =>
        (mem_union.mp hD).elim (fun hD => (mem_filter.mp hD).2)
          (rename_size V _ _ σ.symm (fun D hD => (mem_filter.mp hD).2) D)
      have pos : 0 < highPairMarkRatio (P ∪ Q) (k i) (b i) := by
        unfold highPairMarkRatio highMarkedMass
        exact div_pos (highMarkMean_exp_pos (by omega) _) (pow_pos (sub_pos.mpr βs) _)
      apply (log_le_iff_le_exp pos).mp
      have bound := mg P Q Pr Qr rk qk kp sz
      change log (highPairMarkRatio (P ∪ Q) (k i) (b i)) ≤ 2*S i
      linarith only [bound]
    · exact act (Fin (x i)) V rows cols (b i*j) (L i) xV sj hs.1
        (fun D _ => subset_univ D) (fun D _ => subset_univ D) rcap ccap rdis cdis
    · simp only [Nat.cast_zero,zero_div,sub_zero,q,mul_comm]
  have z : exp (-placementEdgeExponent V rows cols)*
      (∑ j ∈ A i, ∑ σ ∈ Ω j, highPlacementWeight V rows cols (k i) (b i) σ)/((x i).factorial:ℝ) ≤
        exp (2*S i+B+(-6*S i)) := by
    rw [mul_sum,sum_div]
    refine (sum_le_sum point).trans ?_
    rw [← mul_sum,exp_add (2*S i+B) (-6*S i)]
    exact mul_le_mul_of_nonneg_left Q (exp_pos _).le
  rw [exp_add,mul_comm (exp (-placementEdgeExponent univ rows cols)),mul_assoc,mul_div_assoc]
  refine (mul_le_mul_of_nonneg_left z (exp_pos _).le).trans ?_
  rw [← exp_add]
  exact (exp_le_exp.mpr (show d*(b i:ℝ)^2+(2*S i+B+(-6*S i)) ≤ -3*S i by unfold B; nlinarith only [rc])).trans err.le

theorem highSparsePlacement_largeMatch_window {x k b L : ℕ → ℕ} {A : ℕ → Finset ℕ} {δ ε : ℝ}
    (h : Peak x b (1+δ)) (hk : OrderAt x (fun i => (k i:ℝ)) 1)
    (phase : 1/3 < δ) (hl : δ < 1) (ep : 0 < ε)
    (support : ∀ᶠ i in atTop, 4*b i*L i ≤ x i ∧ ∀ j ∈ A i,
      j ≤ k i ∧ 4*b i*(b i*j) ≤ x i ∧ 10*topPoissonMean (x i) (k i) (b i) ≤ j) :
    ∀ᶠ i in atTop, ∀ (rows cols : Finset (Finset (Fin (x i)))),
      (∀ D ∈ rows, D.card ≤ b i) → (∀ D ∈ cols, D.card ≤ b i) →
      (rows : Set (Finset (Fin (x i)))).PairwiseDisjoint id →
      (cols : Set (Finset (Fin (x i)))).PairwiseDisjoint id →
      (topBlocks rows (b i)).card = k i → (topBlocks cols (b i)).card = k i →
      ∀ (Ω : ℕ → Finset (Equiv.Perm (univ : Finset (Fin (x i))))),
      (∀ j ∈ A i, ∀ σ ∈ Ω j,
        (topMatches univ (topBlocks rows (b i)) (topBlocks cols (b i)) σ).card = j) →
      (∀ j ∈ A i, ∀ σ ∈ Ω j, cellOccupancy ((remainingCells univ rows cols (b i) σ).filter
        (fun c => 4*b i < 5*(cellVertices c).card)) ≤ L i) →
      exp (-placementEdgeExponent univ rows cols) *
        (∑ j ∈ A i, ∑ σ ∈ Ω j, highPlacementWeight univ rows cols (k i) (b i) σ)/((x i).factorial:ℝ) ≤ ε := by
  simpa only [zero_mul,add_zero] using highSparsePlacement_largeMatch_charged_window h hk phase hl ep
    (show (0:ℝ) ≤ 0 by rfl) support

end Response.Zigzag.Replica.FibreRepair
