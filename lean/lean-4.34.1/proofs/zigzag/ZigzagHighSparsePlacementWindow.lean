module

public import ZigzagHighPlacementRates
@[expose] public section

/-! Uniform upper bound on the actual high-side pair-placement sum
with small coincidence number and small residual occupancy. -/
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

theorem topTilt_order {x k b : ℕ → ℕ} {δ : ℝ}
    (h : Peak x b (1+δ)) (hk : OrderAt x (fun i => (k i:ℝ)) 1) :
    OrderAt x (fun i => topTilt (x i) (k i) (b i)) (-δ) := by
  have hS : OrderAt x (fun i => topPoissonMean (x i) (k i) (b i)) (1-δ) := by
    have e := (hk.nat 2).div h.amount
    rw [show (2:ℕ)*(1:ℝ)-(1+δ) = 1-δ by push_cast; ring] at e
    exact e.cong (Eventually.of_forall fun i => (topPoissonMean_expected (x i) (k i) (b i)).symm)
  simpa only [topTilt,show (1-δ)-1 = -δ by ring] using hS.div hk

set_option maxHeartbeats 900000 in
theorem highSparsePlacement_small_window {x k b J K : ℕ → ℕ} {A : ℕ → Finset ℕ} {δ ζ ε : ℝ}
    (h : Peak x b (1+δ)) (hk : OrderAt x (fun i => (k i:ℝ)) 1)
    (hJ : OrderAt x (fun i => (J i:ℝ)) (1-δ)) (hK : OrderAt x (fun i => (K i:ℝ)) ζ)
    (phase : 1/3 < δ) (zk : ζ < δ) (zh : ζ < 1/2) (ep : 0 < ε)
    (support : ∀ᶠ i in atTop, ∀ j ∈ A i, j ≤ J i ∧ 2*j ≤ k i ∧
      2*(b i*j+K i) ≤ x i ∧ (j:ℝ) ≤ 10*topPoissonMean (x i) (k i) (b i)) :
    ∀ᶠ i in atTop, ∀ (rows cols : Finset (Finset (Fin (x i)))),
      (∀ D ∈ rows, D.card ≤ b i) → (∀ D ∈ cols, D.card ≤ b i) →
      (rows : Set (Finset (Fin (x i)))).PairwiseDisjoint id →
      (cols : Set (Finset (Fin (x i)))).PairwiseDisjoint id →
      (topBlocks rows (b i)).card = k i → (topBlocks cols (b i)).card = k i →
      ∀ (Ω : ℕ → Finset (Equiv.Perm (univ : Finset (Fin (x i))))),
      (∀ j ∈ A i, ∀ σ ∈ Ω j,
        (topMatches univ (topBlocks rows (b i)) (topBlocks cols (b i)) σ).card = j) →
      (∀ j ∈ A i, ∀ σ ∈ Ω j,
        cellOccupancy (remainingCells univ rows cols (b i) σ) ≤ K i) →
      exp (-placementEdgeExponent univ rows cols) *
        (∑ j ∈ A i, ∑ σ ∈ Ω j, highPlacementWeight univ rows cols (k i) (b i) σ)/((x i).factorial:ℝ) ≤ 1+ε := by
  have smallT : Tendsto (fun a : ℝ => exp (3*a)*(1+a)) (𝓝 0) (𝓝 1) := by
    have tid : Tendsto (fun a : ℝ => a) (𝓝 0) (𝓝 0) := tendsto_id
    have t₁ := (tendsto_const_nhds (x:=(3:ℝ))).mul tid
    have t₂ := (tendsto_const_nhds (x:=(1:ℝ))).add tid
    simpa using (((Real.continuous_exp.tendsto ((3:ℝ)*0)).comp t₁).mul t₂)
  obtain ⟨η,ηp,ηbound⟩ : ∃ η : ℝ, 0 < η ∧ exp (3*η)*(1+η) ≤ 1+ε := by
    have ev := smallT.eventually (gt_mem_nhds (show (1:ℝ) < 1+ε by linarith))
    have ⟨a,ap,ab⟩ := (Metric.mem_nhds_iff.mp ev)
    have ha : a/2 ∈ Metric.ball 0 a := by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (by positivity)]
      linarith
    exact ⟨a/2,by positivity,(ab ha).le⟩
  have hβ := topTilt_order h hk
  have geom := peak_geometry h
  have bmin : ∀ᶠ i in atTop, 2 ≤ b i := geom.mono fun _ p => by omega
  have posK : ∀ᶠ i in atTop, 0 < k i := hk.pos.mono fun _ p => by exact_mod_cast p
  have size : ∀ᶠ i in atTop, 0 < x i ∧ 0 < k i ∧ 2*b i ≤ x i ∧
      ∀ j ∈ A i, j ≤ J i ∧ 2*j ≤ k i ∧ 2*(b i*j) ≤ x i ∧
        (j:ℝ) ≤ 10*topPoissonMean (x i) (k i) (b i) := by
    filter_upwards [geom,posK,support] with i hg kp hs
    obtain ⟨xp,gb,lt,_,sq,_⟩ := hg
    have twice : 2*(b i:ℝ) ≤ x i := by
      have e : ((x i-b i:ℕ):ℝ) ≤ x i := Nat.cast_le.mpr (Nat.sub_le _ _)
      have b₁ : (1:ℝ) ≤ b i := by exact_mod_cast (show 1 ≤ b i by omega)
      nlinarith only [sq,e,mul_nonneg (Nat.cast_nonneg (α:=ℝ) (b i)) (show 0 ≤ (b i:ℝ)-1 by linarith)]
    exact ⟨xp,kp,by exact_mod_cast twice,fun j hj => by obtain ⟨a,b,c,d⟩ := hs j hj; exact ⟨a,b,by omega,d⟩⟩
  have t := ((OrderAt.fixed h.large (by norm_num : (0:ℝ)<2)).mul (hβ.nat 2)).smaller
    (OrderAt.fixed h.large zero_lt_one) h.large (by norm_num; linarith)
  obtain ⟨saddle,svar,fall⟩ := sparse_top_rates h.large (OrderAt.base h.large) hk h.small hJ h.amount phase
  have pois := sparse_top_extraction_window (A:=A) size saddle svar fall (tendsto_const_nhds (x:=(0:ℝ))) ηp
  have errs := (highPlacementError_zero h.large h.small hβ hJ hK phase zk zh).eventually (gt_mem_nhds ηp)
  have acts := scaledPlacementTerm_intermediate_window h (by linarith) ηp
  have mark := highPairMarkRatio_sparse_window h.large (OrderAt.base h.large) h.small bmin hβ phase ηp
  filter_upwards [geom,posK,support,t,pois,errs,acts,mark] with
    i hg kp hs ht hp he ha hm rows cols rcap ccap rdis cdis rk ck Ω co occ
  let V : Finset (Fin (x i)) := univ
  let edge := placementEdgeExponent V rows cols
  let p := topPairExponent (x i) (k i) (b i)
  let q := topCoincidenceFactor (x i) (k i) (b i)
  have xV : V.card = x i := by simp [V]
  have er : residualActivity V rows cols (b i)-edge ≤ η := by
    have B := residualActivity_le V rows cols (by omega : 3 ≤ b i) (by rw [xV]; exact hg.2.2.1)
      (fun D _ => subset_univ D) (fun D _ => subset_univ D) rcap ccap rdis cdis
    have ha' : ∑ j ∈ Ico 3 (b i), scaledPlacementTerm V.card (b i) j ≤ η := by simpa only [xV] using ha
    unfold edge placementEdgeExponent
    change _ ≤ η
    have E := B.trans (add_le_add_right ha' _)
    linarith only [E]
  have point (j : ℕ) (hj : j ∈ A i) :
      exp (-edge)*(∑ σ ∈ Ω j, highPlacementWeight V rows cols (k i) (b i) σ)/((x i).factorial:ℝ) ≤
        exp (3*η)*(q j*exp (p j)) := by
    obtain ⟨hJ',_,hK',jcap⟩ := hs j hj
    have e := highPlacementPair_small hg.1 (by omega : 2 ≤ b i) kp rows cols rcap ccap rdis cdis rk ck
      (Ω j) hK' (co j hj) (occ j hj) ht.le (err:=η)
    have e' := e (fun σ hσ => by
      let P := topBlocks rows (b i)
      let Q := Slots.rename σ.symm (topBlocks cols (b i))
      have Pr : (P : Set (Finset (Fin (x i)))).PairwiseDisjoint id :=
        fun D hD E hE neq => rdis (mem_filter.mp hD).1 (mem_filter.mp hE).1 neq
      have Cr : ((topBlocks cols (b i) : Finset (Finset (Fin (x i)))) : Set (Finset (Fin (x i)))).PairwiseDisjoint id :=
        fun D hD E hE neq => cdis (mem_filter.mp hD).1 (mem_filter.mp hE).1 neq
      have Qr := rename_pairwiseDisjoint V _ σ.symm Cr
      have qk : Q.card = k i := (rename_card V _ σ.symm).trans ck
      have size : ∀ D ∈ P ∪ Q, D.card = b i := fun D hD =>
        (mem_union.mp hD).elim (fun hD => (mem_filter.mp hD).2)
          (rename_size V _ _ σ.symm (fun D hD => (mem_filter.mp hD).2) D)
      have jj : ((P ∩ Q).card:ℝ) ≤ 10*topPoissonMean (x i) (k i) (b i) := by
        rw [← topMatches_eq_inter_rename V,co j hj σ hσ]
        exact jcap
      have e := (le_abs_self (log (highPairMarkRatio (P ∪ Q) (k i) (b i))-highMarkLeading P Q (k i) (b i))).trans
        (hm P Q Pr Qr rk qk kp size jj)
      change log (highPairMarkRatio (P ∪ Q) (k i) (b i)) ≤ highMarkLeading P Q (k i) (b i)+η
      linarith only [e])
    refine e'.trans ?_
    have ee := (highPlacementError_mono (x:=x i) (k:=k i) (b:=b i) (K:=K i) hJ').trans he.le
    have qn : 0 ≤ q j := by unfold q topCoincidenceFactor; positivity
    rw [show exp (3*η)*(q j*exp (p j)) = q j*exp (3*η+p j) by rw [exp_add]; ring]
    apply mul_le_mul_of_nonneg_left _ qn
    apply exp_le_exp.mpr
    unfold highPlacementError at ee
    change p j + η + (residualActivity V rows cols (b i)-edge) + _ ≤ 3*η+p j
    linarith only [er,ee]
  change exp (-edge)*(∑ j ∈ A i, ∑ σ ∈ Ω j, highPlacementWeight V rows cols (k i) (b i) σ)/_ ≤ _
  rw [mul_sum,sum_div]
  refine (sum_le_sum point).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (by simpa only [add_zero,p,q] using hp) (exp_pos _).le).trans ηbound

end Response.Zigzag.Replica.FibreRepair
