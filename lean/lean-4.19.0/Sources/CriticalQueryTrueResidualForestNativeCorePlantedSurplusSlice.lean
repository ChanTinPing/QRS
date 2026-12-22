module

public import CriticalQueryTrueResidualForestNativeCorePlantedSurplusEagerCap
public import CriticalQueryTrueResidualForestNativeCorePlantedSurplusClean
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

set_option maxHeartbeats 1500000 in
theorem forest_planted_surplus_eager_total_cost
    (G : SimpleGraph V) [DecidableRel G.Adj] (K S : Finset V) (hKS : K⊆S)
    (k Δ B L n : ℕ) (hk : k≤((univ:Finset V)\K).card)
    (hQ : k=(S∩((univ:Finset V)\K)).card)
    (hΔ : ∀ x,(neighbors G x).card≤Δ)
    (hB : ∀ x y,x≠y→(hostHits G x (neighbors G y)).card≤B)
    (hReach : (forestPlantedReachSet G S K).card≤L)
    (N : ℝ) (hN : 0<N) (hPop : N+(n:ℝ)*(Δ:ℝ)≤(((univ:Finset V)\K).card:ℝ))
    (m : ℕ) (h : List (Arrival (V:=V)))
    (hh : ForestPlantedEagerHistory G (forestPlantedCursor K k hk) S h)
    (hLen : h.length+m≤n) :
    let T := forestPlantedCursor K k hk
    let cost := fun hs=>forestPlantedSurplusRowCost G (canonicalHistory G T hs)
    cumulativeCost cost m h (forestPlantedEagerTape G (canonicalHistory G T h) S m)≤
      (m:ℝ)*((L:ℝ)*(B:ℝ)*((k:ℝ)/N)) := by
  induction m generalizing h with
  | zero => simp [cumulativeCost]
  | succ m ih =>
    let T := forestPlantedCursor K k hk
    let F := canonicalHistory G T h
    let a := forestPlantedEagerAnswer G F S
    let cost := fun hs=>forestPlantedSurplusRowCost G (canonicalHistory G T hs)
    have hStep := forest_planted_actual_surplus_cost_on_small_reach G K S hKS k Δ B L n hk hQ
      hΔ hB hReach N hN hPop hh (by omega)
    have hn' : (a::h).length+m≤n := by simp only [List.length_cons]; omega
    have hNext := ih (a::h) (.step hh) hn'
    change forestPlantedSurplusRowCost G F+
      cumulativeCost cost m (a::h) (forestPlantedEagerTape G (canonicalAdvance G F a) S m)≤_
    have he : ((m+1:ℕ):ℝ)=(m:ℝ)+1 := Nat.cast_succ m
    rw [he,add_mul,one_mul]
    exact (add_le_add hStep hNext).trans_eq (add_comm _ _)

set_option maxHeartbeats 2000000 in
theorem forest_planted_surplus_slice_on_small_reach
    (G : SimpleGraph V) [DecidableRel G.Adj] (K : Finset V)
    (k Δ B L n : ℕ) (hk : k≤((univ:Finset V)\K).card)
    (hΔ : ∀ x,(neighbors G x).card≤Δ)
    (hB : ∀ x y,x≠y→(hostHits G x (neighbors G y)).card≤B)
    (N : ℝ) (hN : 0<N) (hPop : N+(n:ℝ)*(Δ:ℝ)≤(((univ:Finset V)\K).card:ℝ)) :
    let T := forestPlantedCursor K k hk
    let bad := fun hs=>forestPlantedSurplusAnswer G (canonicalHistory G T hs)
    sliceMean (univ\K) k (fun X=>
      if (forestPlantedReachSet G (K∪X) K).card≤L ∧
        anyError bad n [] (forestPlantedEagerTape G T X n) then (1:ℝ) else 0)≤
      (n:ℝ)*((L:ℝ)*(B:ℝ)*((k:ℝ)/N)) := by
  classical
  intro T bad
  let U := (univ : Finset V)\K
  let cost := fun hs=>forestPlantedSurplusRowCost G (canonicalHistory G T hs)
  let a := (n:ℝ)*((L:ℝ)*(B:ℝ)*((k:ℝ)/N))
  have hA : 0≤a := by positivity
  have hBgt := forest_planted_surplus_path_under_budget G T n [] a hA
  dsimp only at hBgt
  let F := fun w : Path (Arrival (V:=V)) n=>
    anyError bad n [] w∧cumulativeCost cost n [] w≤a
  change probability (pathLaw (trueComponentKernel G T) [] n) F≤a at hBgt
  have hU : T.state.unseen=U := by simp [T,U,forestPlantedCursor,forestPlantedFIFOState]
  have hSlice : retainedSliceLaw T.state.unseen T.quota T.valid=retainedSliceLaw U k hk := by
    have he : (⟨T.state.unseen,T.valid⟩ : {X : Finset V // k≤X.card})=⟨U,hk⟩ := Subtype.ext hU
    exact congrArg (fun X : {X : Finset V // k≤X.card}=>retainedSliceLaw X.val k X.property) he
  have hRef : sliceMean U k (fun X=>if F (forestPlantedEagerTape G T X n) then (1:ℝ) else 0)≤a := by
    rw [←pathMean_sliceLaw U k hk]
    have he : pathMean (retainedSliceLaw U k hk)
      (fun X=>if F (forestPlantedEagerTape G T X n) then (1:ℝ) else 0)=
        probability (pathLaw (trueComponentKernel G T) [] n) F := by
      rw [forest_probability_indicator_as_mean,←forest_planted_eager_full_law G T n,pathMean_mapLaw,hSlice]
      congr 1
      funext X
      by_cases h : F (forestPlantedEagerTape G T X n) <;> simp [Function.comp_apply,h]
    exact he.le.trans hBgt
  apply le_trans _ hRef
  unfold sliceMean
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro X hX
  by_cases hE : (forestPlantedReachSet G (K∪X) K).card≤L ∧
      anyError bad n [] (forestPlantedEagerTape G T X n)
  · rw [ite_eq_left hE]
    apply le_of_eq
    symm
    apply ite_eq_left
    refine ⟨hE.2,?_⟩
    let S := K∪X
    have hXS := (mem_powersetCard.mp hX).1
    have hUP : S∩U=X := by
      ext v
      by_cases hv : v∈X
      · have h := hXS hv
        simp [S,U,hv,(mem_sdiff.mp h).2]
      · simp [S,U,hv]
    have hQ : k=(S∩U).card := by rw [hUP,(mem_powersetCard.mp hX).2]
    have hTape : forestPlantedEagerTape G T X n=forestPlantedEagerTape G T S n :=
      forest_planted_eager_unseen G T X S (by
        rw [hU,hUP,inter_eq_left.mpr hXS]) n
    rw [hTape]
    exact forest_planted_surplus_eager_total_cost G K S subset_union_left k Δ B L n hk hQ
      hΔ hB hE.1 N hN hPop n [] .nil (by simp)
  · rw [ite_eq_right hE]
    split_ifs <;> norm_num

#print axioms forest_planted_surplus_slice_on_small_reach
end
end JSP960.CriticalQuery.FixedSample
