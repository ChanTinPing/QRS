module

public import ZigzagHighLargeMatchWindow
@[expose] public section

/-! The high-side tail with few common top matches and many
residual witness points. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

theorem highMarkLeading_small_upper {x k b : ℕ} (hk : 0 < k) (kx : k ≤ x)
    (P Q : Finset (Finset (Fin x))) (small : ((P ∩ Q).card:ℝ) ≤ 10*topPoissonMean x k b) :
    highMarkLeading P Q k b ≤ -topPoissonMean x k b+22*(x:ℝ)*(topTilt x k b)^2 := by
  let S := topPoissonMean x k b
  let β := topTilt x k b
  have e : S = β*k := by unfold β topTilt; rw [div_mul_cancel₀ _ (by exact_mod_cast hk.ne')]
  have Sn : 0 ≤ S := by unfold S topPoissonMean; positivity
  have βn : 0 ≤ β := by unfold β topTilt; positivity [Sn]
  have hD : ((topVertices P ∩ topVertices Q).card:ℝ) ≤ x := by
    exact_mod_cast (card_le_univ (topVertices P ∩ topVertices Q)).trans_eq (Fintype.card_fin x)
  have j := mul_le_mul_of_nonneg_left small (show 0 ≤ 2*β by positivity)
  have d := mul_le_mul_of_nonneg_left hD (show 0 ≤ 2*β^2 by positivity)
  have xk := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr kx : (k:ℝ) ≤ x) (sq_nonneg β)
  have loss : 0 ≤ (5/2:ℝ)*((b:ℝ)^2*S^2/x) := by positivity
  change -S+2*β*(P ∩ Q).card-β*S+2*β^2*(topVertices P ∩ topVertices Q).card-
    (5/2:ℝ)*((b:ℝ)^2*S^2/x) ≤ -S+22*(x:ℝ)*β^2
  rw [show topPoissonMean x k b = S from rfl,e] at j
  nlinarith only [j,d,xk,loss,mul_nonneg βn Sn]

set_option maxHeartbeats 1000000 in
theorem highSparsePlacement_largeOccupancy_charged_window {x k b J K L : ℕ → ℕ} {A : ℕ → Finset ℕ} {δ ζ ε d₀ : ℝ}
    (h : Peak x b (1+δ)) (hk : OrderAt x (fun i => (k i:ℝ)) 1)
    (hJ : OrderAt x (fun i => (J i:ℝ)) (1-δ)) (hK : OrderAt x (fun i => (K i:ℝ)) ζ)
    (phase : 1/3 < δ) (zp : 0 < ζ) (ζlow : 1-2*δ < ζ) (ep : 0 < ε) (dn : 0 ≤ d₀)
    (support : ∀ᶠ i in atTop, 4*b i*L i ≤ x i ∧ ∀ j ∈ A i,
      j ≤ J i ∧ j ≤ k i ∧ 4*b i*(b i*j) ≤ x i ∧ (j:ℝ) ≤ 10*topPoissonMean (x i) (k i) (b i)) :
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
      (∀ j ∈ A i, ∀ σ ∈ Ω j, K i ≤ cellOccupancy (remainingCells univ rows cols (b i) σ)) →
      exp (-placementEdgeExponent univ rows cols+d₀*(b i:ℝ)^2) *
        (∑ j ∈ A i, ∑ σ ∈ Ω j, highPlacementWeight univ rows cols (k i) (b i) σ)/((x i).factorial:ℝ) ≤ ε := by
  let S i := topPoissonMean (x i) (k i) (b i)
  let β i := topTilt (x i) (k i) (b i)
  let r i := (b i:ℝ)*J i/x i
  let t i := (b i:ℝ)*r i
  let F i := (K i:ℝ)/(2*(b i:ℝ))
  let C i := chargedResidualConstant*(b i:ℝ)^2
  let X := OrderAt.base h.large
  let W (c : ℝ) (p : 0 < c) := OrderAt.fixed h.large p
  have hS := topPoissonMean_order h hk
  have hβ := topTilt_order h hk
  have ht : OrderAt x t (-δ) := by
    have e := h.small.mul ((h.small.mul hJ).div X)
    simpa only [t,r,zero_add,show 1-δ-1 = -δ by ring] using e
  have hF : OrderAt x F ζ := by simpa only [F,zero_add,sub_zero] using hK.div ((W 2 (by norm_num)).mul h.small)
  have hC : OrderAt x (fun i => (chargedResidualConstant+d₀)*(b i:ℝ)^2) 0 := by
    simpa only [mul_zero,zero_add] using
      (W (chargedResidualConstant+d₀) (by unfold chargedResidualConstant; positivity)).mul (h.small.nat 2)
  have hM := (W 22 (by norm_num)).mul (X.mul (hβ.nat 2))
  have hT := (W 2 (by norm_num)).mul (hS.mul ht)
  have hB := (((W 1 zero_lt_one).add hM h.large).add hC h.large).add hT h.large
  have comp := hB.smaller hF h.large (by
    simp only [zero_add,Nat.cast_ofNat]
    exact max_lt (max_lt (max_lt zp (by linarith)) zp) (by linarith))
  have tSmall := ht.smaller (W 1 zero_lt_one) h.large (by linarith)
  have βsmall := hβ.smaller (W 1 zero_lt_one) h.large (by linarith)
  have bmin : ∀ᶠ i in atTop, 2 ≤ b i := (peak_geometry h).mono (fun _ g => by omega)
  have kp : ∀ᶠ i in atTop, 0 < k i := hk.pos.mono (fun _ e => by exact_mod_cast e)
  have tend : Tendsto (fun i => exp (-F i)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,neg_one_mul] using
      tendsto_exp_atBot.comp ((tendsto_order_positive hF h.large zp).const_mul_atTop_of_neg (by norm_num : (-1:ℝ)<0))
  have mark := highPairMarkRatio_sparse_window h.large X h.small bmin hβ phase zero_lt_one
  filter_upwards [peak_geometry h,kp,support,tSmall,βsmall,comp,mark,residualChargedActivity_window h (by linarith),
    tend.eventually (gt_mem_nhds ep)] with i hg kp hs ts βs er mg act err rows cols rcap ccap rdis cdis rk ck Ω co large occ
  let V : Finset (Fin (x i)) := univ
  let q := topCoincidenceFactor (x i) (k i) (b i)
  let m := -S i+22*(x i:ℝ)*(β i)^2+1
  let d := m-(K i:ℝ)/b i+C i
  obtain ⟨xp,hb,hlt,_,_,_⟩ := hg
  have xV : V.card = x i := by simp [V]
  have Q := topCoincidence_sum_le (A i) xp kp hlt.le (r:=r i) (fun j hj => by
    obtain ⟨jJ,jk,sj,_⟩ := hs.2 j hj
    have room := sparse_half_room xp hb sj hs.1
    refine ⟨room.1,jk,?_⟩
    unfold r
    have xx : 0 < (x i:ℝ) := by exact_mod_cast xp
    rw [mul_comm (x i:ℝ),div_mul_cancel₀ _ xx.ne',Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr jJ) (by positivity))
  have point (j) (hj : j ∈ A i) :
      exp (-placementEdgeExponent V rows cols)*(∑ σ ∈ Ω j, highPlacementWeight V rows cols (k i) (b i) σ)/((x i).factorial:ℝ) ≤
        exp d*q j := by
    obtain ⟨jJ,jk,sj,jcap⟩ := hs.2 j hj
    have room := sparse_half_room xp hb sj hs.1
    have e := highPlacementWeight_tail_le (by omega : 2 ≤ b i) room.2.1 room.2.2 rows cols rcap ccap rdis cdis rk ck
      (Ω j) (co j hj) (large j hj) (occ j hj) (m:=m) (B:=C i)
    refine (e (fun σ hσ => ?_) ?_).trans_eq (by unfold d q; rw [mul_comm])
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
      have cap : ((P ∩ Q).card:ℝ) ≤ 10*S i := by rw [← topMatches_eq_inter_rename V,co j hj σ hσ]; exact jcap
      have kx : k i ≤ x i := (Nat.le_mul_of_pos_left _ (by omega : 0 < b i)).trans
        (highMark_partition_size Pr rk (fun D hd => sz D (mem_union_left _ hd)))
      have gm := (le_abs_self (log (highPairMarkRatio (P ∪ Q) (k i) (b i))-highMarkLeading P Q (k i) (b i))).trans
        (mg P Q Pr Qr rk qk kp sz cap)
      have bound := highMarkLeading_small_upper kp kx P Q cap
      have pos : 0 < highPairMarkRatio (P ∪ Q) (k i) (b i) := by
        unfold highPairMarkRatio highMarkedMass
        exact div_pos (highMarkMean_exp_pos (by omega) _) (pow_pos (sub_pos.mpr βs) _)
      apply (log_le_iff_le_exp pos).mp
      unfold m S β
      linarith only [gm,bound]
    · exact act (Fin (x i)) V rows cols (b i*j) (L i) xV sj hs.1
        (fun D _ => subset_univ D) (fun D _ => subset_univ D) rcap ccap rdis cdis
  have z : exp (-placementEdgeExponent V rows cols) *
      (∑ j ∈ A i, ∑ σ ∈ Ω j, highPlacementWeight V rows cols (k i) (b i) σ)/((x i).factorial:ℝ) ≤
        exp (d+S i*exp (t i)) := by
    rw [mul_sum,sum_div]
    refine (sum_le_sum point).trans ?_
    rw [← mul_sum,exp_add d (S i*exp (t i))]
    exact mul_le_mul_of_nonneg_left Q (exp_pos _).le
  rw [exp_add,mul_comm (exp (-placementEdgeExponent univ rows cols)),mul_assoc,mul_div_assoc]
  refine (mul_le_mul_of_nonneg_left z (exp_pos _).le).trans ?_
  rw [← exp_add]
  refine (exp_le_exp.mpr ?_).trans err.le
  have tn : 0 ≤ t i := by unfold t r; positivity
  have ex := Real.abs_exp_sub_one_le (by rw [abs_of_nonneg tn]; exact ts.le : |t i| ≤ 1)
  rw [abs_of_nonneg tn] at ex
  have Sn : 0 ≤ S i := by unfold S topPoissonMean; positivity
  have ex' := mul_le_mul_of_nonneg_left ((le_abs_self (exp (t i)-1)).trans ex) Sn
  change d₀*(b i:ℝ)^2+(d+S i*exp (t i)) ≤ -F i
  unfold d m F C
  have eq : (K i:ℝ)/b i = 2*((K i:ℝ)/(2*(b i:ℝ))) := by ring
  rw [eq]
  nlinarith only [er,ex']

theorem highSparsePlacement_largeOccupancy_window {x k b J K L : ℕ → ℕ} {A : ℕ → Finset ℕ} {δ ζ ε : ℝ}
    (h : Peak x b (1+δ)) (hk : OrderAt x (fun i => (k i:ℝ)) 1)
    (hJ : OrderAt x (fun i => (J i:ℝ)) (1-δ)) (hK : OrderAt x (fun i => (K i:ℝ)) ζ)
    (phase : 1/3 < δ) (zp : 0 < ζ) (ζlow : 1-2*δ < ζ) (ep : 0 < ε)
    (support : ∀ᶠ i in atTop, 4*b i*L i ≤ x i ∧ ∀ j ∈ A i,
      j ≤ J i ∧ j ≤ k i ∧ 4*b i*(b i*j) ≤ x i ∧ (j:ℝ) ≤ 10*topPoissonMean (x i) (k i) (b i)) :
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
      (∀ j ∈ A i, ∀ σ ∈ Ω j, K i ≤ cellOccupancy (remainingCells univ rows cols (b i) σ)) →
      exp (-placementEdgeExponent univ rows cols) *
        (∑ j ∈ A i, ∑ σ ∈ Ω j, highPlacementWeight univ rows cols (k i) (b i) σ)/((x i).factorial:ℝ) ≤ ε := by
  simpa only [zero_mul,add_zero] using highSparsePlacement_largeOccupancy_charged_window h hk hJ hK phase zp ζlow ep
    (show (0:ℝ) ≤ 0 by rfl) support

end Response.Zigzag.Replica.FibreRepair
