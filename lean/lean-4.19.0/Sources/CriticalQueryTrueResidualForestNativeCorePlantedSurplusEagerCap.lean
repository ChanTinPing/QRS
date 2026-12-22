module

public import CriticalQueryTrueResidualForestNativeCorePlantedSurplusBudget
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

set_option maxHeartbeats 1300000 in
theorem forest_planted_actual_surplus_cost_on_small_reach
    (G : SimpleGraph V) [DecidableRel G.Adj] (K S : Finset V) (hKS : K⊆S)
    (k Δ B L n : ℕ) (hk : k≤((univ:Finset V)\K).card)
    (hQ : k=(S∩((univ:Finset V)\K)).card)
    (hΔ : ∀ x,(neighbors G x).card≤Δ)
    (hB : ∀ x y,x≠y→(hostHits G x (neighbors G y)).card≤B)
    (hReach : (forestPlantedReachSet G S K).card≤L)
    (N : ℝ) (hN : 0<N) (hPop : N+(n:ℝ)*(Δ:ℝ)≤(((univ:Finset V)\K).card:ℝ))
    {h : List (Arrival (V:=V))} (hh : ForestPlantedEagerHistory G (forestPlantedCursor K k hk) S h)
    (hLen : h.length≤n) :
    forestPlantedSurplusRowCost G (canonicalHistory G (forestPlantedCursor K k hk) h)≤
      (L:ℝ)*(B:ℝ)*((k:ℝ)/N) := by
  classical
  let T := forestPlantedCursor K k hk
  let F := canonicalHistory G T h
  have hI : liveInvariant G S T.state :=
    forest_planted_fifo_start G univ S K.toList K.nodup_toList (by simpa using hKS) (subset_univ _)
  have hq : T.quota=(S∩T.state.unseen).card := by simpa [T,forestPlantedCursor,forestPlantedFIFOState] using hQ
  obtain ⟨hQF,ys,hRun,hNo,hYr⟩ := forest_planted_eager_history_legal G T S hq hh
  have hInv := hRun.invariant G S hI
  change liveInvariant G S F.state at hInv
  have hReach' := (forest_seeded_fifo_reachability G univ S K.toList (by simpa using hKS)
    (show TrueBFSRun G S (forestPlantedFIFOState univ K.toList) ys F.state from hRun) hNo).1
  have hW : (oldActive F.state).card≤L := by
    apply le_trans _ hReach
    apply card_le_card
    intro x hx
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    simpa only [toList_toFinset] using hReach' x (mem_union_right _ hx)
  change forestPlantedSurplusRowCost G F≤_
  cases ha : F.state.queue.current with
  | nil => simp only [forestPlantedSurplusRowCost,forestPlantedSurplusSites,ha,card_empty,Nat.cast_zero,zero_mul]; positivity
  | cons x old =>
    have hx : x∈oldActive F.state := by simp [oldActive,active,ha]
    have hxP : x∉F.state.processed := fun he=>disjoint_left.mp hInv.2.2.2.1 hx he
    have hDeg (v : V) : degreeReal G v≤(Δ:ℝ) := by unfold degreeReal; exact_mod_cast hΔ v
    have hCode (v : V) : codegreeOff G v x≤(B:ℝ) := by
      by_cases hv : v=x
      · subst v
        simp [codegreeOff]
      · unfold codegreeOff
        rw [ite_eq_right hv]
        exact_mod_cast hB v x hv
    obtain ⟨hSub,hDeplete,_,_⟩ := forest_planted_physical_row_depletion G K S
      (show TrueBFSRun G S (forestPlantedFIFOState univ K.toList) ys F.state from hRun)
      hNo x hxP Δ B hDeg hCode
    have hYr' : (ys.length:ℝ)≤n := by exact_mod_cast hYr.trans hLen
    have hFU : N≤(F.state.unseen.card:ℝ) := by
      have h := mul_le_mul_of_nonneg_right hYr' (Nat.cast_nonneg Δ : 0≤(Δ:ℝ))
      linarith only [h,hDeplete,hPop]
    have hQle : F.quota≤k := by
      change F.quota=(S∩F.state.unseen).card at hQF
      rw [hQF,hQ]
      exact card_le_card (inter_subset_inter Subset.rfl hSub)
    have hRate : (F.quota:ℝ)/F.state.unseen.card≤(k:ℝ)/N := by
      have h := div_le_div_of_nonneg_right (show (F.quota:ℝ)≤k by exact_mod_cast hQle)
        (Nat.cast_nonneg F.state.unseen.card)
      exact h.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg k) hN hFU)
    exact forest_planted_surplus_row_cost_cap G F L B ((k:ℝ)/N) hB hW hRate

theorem forest_planted_surplus_cost_budget_0795
    (R A n L B q : ℝ) (hR : 0<R) (hA : 0≤A)
    (hnU : n≤A*R^(41/100:ℝ)) (hL : 0≤L) (hLU : L≤A*R^(41/100:ℝ))
    (hB : 0≤B) (hBU : B≤R^(1/200:ℝ)) (hq : 0≤q) (hqU : q≤8/R) :
    n*(L*B*q)≤8*A^2*R^(-7/40:ℝ) := by
  have h := mul_le_mul (mul_le_mul (mul_le_mul hnU hLU hL (by positivity))
    hBU hB (by positivity)) hqU hq (by positivity)
  refine (le_of_eq (by ring : n*(L*B*q)=n*L*B*q)).trans (h.trans_eq ?_)
  have he : R^(41/100:ℝ)*R^(41/100:ℝ)*R^(1/200:ℝ)/R=R^(-7/40:ℝ) := by
    rw [←Real.rpow_add hR,←Real.rpow_add hR,show R^(41/100+41/100+1/200:ℝ)/R=
      R^(41/100+41/100+1/200:ℝ)/R^(1:ℝ) by rw [Real.rpow_one],←Real.rpow_sub hR]
    congr 1
    norm_num
  rw [←he]
  ring

#print axioms forest_planted_actual_surplus_cost_on_small_reach
#print axioms forest_planted_surplus_cost_budget_0795
end
end JSP960.CriticalQuery.FixedSample
