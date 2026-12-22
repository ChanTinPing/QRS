module

public import CriticalQueryTrueResidualForestNativeCorePlantedCostExact
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO Reference
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem forest_planted_reach_cap_pays_actual_cost
    (G : SimpleGraph V) [DecidableRel G.Adj] (K S : Finset V)
    (hKS : K⊆S) (k : ℕ) (hk : k≤((univ:Finset V)\K).card)
    (hQ : k=(S∩((univ:Finset V)\K)).card)
    (W n : ℕ) (μ h : ℝ) (hμ : 0≤μ) (hh : 0<h) (hμh : h≤μ)
    (L d₀ d B nMin qMin D J : ℝ)
    (hReach : ((forestPlantedReachSet G S K).card:ℝ)≤L)
    (hD : 0<D) (hd : 0≤d) (hDeg : ∀ x,d₀≤degreeReal G x ∧ degreeReal G x≤d)
    (hW : ∀ x,(neighbors G x).card≤W+2)
    (hB : ∀ x y,codegreeOff G x y≤B)
    (hnM : 0<nMin) (hkM : (k:ℝ)<nMin) (hqM : 0<qMin) :
    let U₀ := (univ:Finset V)\K
    let N₀ := (U₀.card:ℝ)
    let q₀ := (k:ℝ)/N₀
    let b := (K.card:ℝ)+(n:ℝ)*B
    let u := (L+q₀*(n:ℝ)*d)/nMin
    let C := 8*d/nMin+4*d*(q₀+u)^2+(2/h)*((d*u)^2+(q₀*b)^2+J^2)
    let A := (2/h)*(q₀*D)^2
    nMin+d+(n:ℝ)*d≤N₀ → qMin*N₀≤(k:ℝ)-L →
    b≤d₀ → h≤(d₀-b)*qMin → |q₀*D-μ|≤J →
    let T := forestPlantedCursor K k hk
    forestPlantedGoodEager G T S (forestPlantedTrueCountCost G T W μ hμ)
      (fun x=>(degreeReal G x/D-1)^2) C A n [] := by
  dsimp only
  intro hSize hMin hb hLow hJ
  let N₀ := (((univ:Finset V)\K).card:ℝ)
  let q₀ := (k:ℝ)/N₀
  let b := (K.card:ℝ)+(n:ℝ)*B
  let u := (L+q₀*(n:ℝ)*d)/nMin
  let C := 8*d/nMin+4*d*(q₀+u)^2+(2/h)*((d*u)^2+(q₀*b)^2+J^2)
  let A := (2/h)*(q₀*D)^2
  let T := forestPlantedCursor K k hk
  have hI : liveInvariant G S T.state := forest_planted_fifo_start G univ S K.toList
    (nodup_toList _) (by simpa using hKS) (subset_univ _)
  have hQ' : T.quota=(S∩T.state.unseen).card := by simpa [T,forestPlantedCursor,forestPlantedFIFOState] using hQ
  change forestPlantedGoodEager G T S _ _ C A n []
  apply forest_planted_actual_history_cost G T S _ _ C A n [] (.nil)
  intro a ha hal
  let F := canonicalHistory G T a
  obtain ⟨hQuota,ys,hRun,hNo,hLen⟩ := forest_planted_eager_history_legal G T S hQ' ha
  have hInv := hRun.invariant G S hI
  change liveInvariant G S F.state at hInv
  have hWidth := forest_planted_eager_width_exact G T S hI hQ' W hW ha
  change F.quota=(S∩F.state.unseen).card at hQuota
  cases hf : F.state.queue.current with
  | nil =>
    have hz := hInv.2.2.2.2.2.2.2 hf
    have hW0 : forestPlantedVisibleWidth (active T.state.queue).length W
        (a.map (forestPlantedArrivalCount (V:=V) W))=0 := by
      rw [hWidth]
      simp [F,active,hf,hz]
    have hL : forestPlantedTrueCountCost G T W μ hμ a=0 := by
      unfold forestPlantedTrueCountCost trueComponentKernel forestPlantedVisibleKernel
      dsimp only
      rw [ite_eq_right (by simp [F,hf]),ite_eq_left hW0]
      have H : mapLaw (arrivalPointLaw (V:=V) none) (forestPlantedArrivalCount (V:=V) W)=dummy none := by
        apply eqLaw_of_mass
        funext z
        change (∑ a : Arrival (V:=V),if forestPlantedArrivalCount (V:=V) W a=z then
          (if a=none then (1:ℝ) else 0) else 0) = _
        have he (a : Arrival (V:=V)) :
            (if forestPlantedArrivalCount (V:=V) W a=z then (if a=none then (1:ℝ) else 0) else 0)=
              if a=none then (if z=none then (1:ℝ) else 0) else 0 := by
          by_cases h : a=none <;> simp [h,forestPlantedArrivalCount,eq_comm]
        simp only [he,sum_ite_eq',mem_univ,ite_true,dummy]
        by_cases hz : z=none <;> simp [hz]
      rw [H,hsq_self]
    rw [hL]
    change 0≤C+A*forestPlantedParentHere F (fun x=>(degreeReal G x/D-1)^2)
    simp only [forestPlantedParentHere,hf,mul_zero,add_zero]
    unfold C
    exact add_nonneg (add_nonneg (div_nonneg (mul_nonneg (by norm_num) hd) hnM.le)
      (mul_nonneg (mul_nonneg (by norm_num) hd) (sq_nonneg _)))
      (mul_nonneg (div_nonneg (by norm_num) hh.le) (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)))
  | cons x old =>
    have hx : x∉F.state.processed := fun hx=>disjoint_left.mp hInv.2.2.2.1
      (by simp [oldActive,active,hf]) hx
    have hLen' : (ys.length:ℝ)≤n := by
      apply Nat.cast_le.mpr
      simp only [List.length_nil,zero_add] at hal
      omega
    change TrueBFSRun G S (forestPlantedFIFOState univ K.toList) ys F.state at hRun
    have H := forest_planted_physical_count_box G K S hKS hRun hNo x hx L n d₀ d B nMin qMin
      hLen' hReach (fun y=>(hDeg y).2) (hDeg x).1 (fun y=>hB y x)
    dsimp only at H
    rw [←hQ] at H
    obtain ⟨hkp,hNu,hm0,hm1,hRate,hqLo,hMean⟩ := H hnM hSize hqM hMin hb
    rw [←hQuota] at hkp hMean hRate hqLo
    have hF0 : 0<F.quota := Nat.cast_pos.mp hkp
    let k' := F.quota-1
    have hk' : F.quota=k'+1 := by unfold k'; omega
    have hNreal : (k:ℝ)<F.state.unseen.card := by
      have hm : 0≤((hostHits G x F.state.unseen).card:ℝ) := Nat.cast_nonneg _
      linarith only [hkM,hNu,hm]
    have hFk : F.quota≤k := by
      rw [hQuota,hQ]
      exact (forest_planted_physical_quota_depletion G K S hKS (nodup_toList K) hRun hNo).1
    have hN : k'+1<F.state.unseen.card := by
      rw [←hk']
      exact hFk.trans_lt (Nat.cast_lt.mp hNreal)
    have hLessR : ((hostHits G x F.state.unseen).card:ℝ)<(F.state.unseen.card:ℝ) := by
      linarith only [hNu,hnM]
    have hLess : (hostHits G x F.state.unseen).card<F.state.unseen.card := Nat.cast_lt.mp hLessR
    have hWindow : (hostHits G x F.state.unseen).card≤W+2 := by
      apply le_trans (card_le_card ?_) (hW x)
      intro y hy
      simp [hostHits,neighbors] at *
      exact hy.2
    have hkR : ((k':ℝ)+1)=(F.quota:ℝ) := by exact_mod_cast hk'.symm
    have hRate' : |((F.quota:ℝ)/F.state.unseen.card)-q₀|≤u := hRate
    have hQU : (F.quota:ℝ)/F.state.unseen.card≤q₀+u := by
      linarith only [(abs_le.mp hRate').2]
    have hBnd := forest_planted_fifo_hsq_uniform_plus_degree G T a x old hf k' W hk' hN
      hLess hWindow μ h hμ hh (by rw [hkR]; exact hLow.trans hMean) hμh
      q₀ (q₀+u) d D nMin b u J (by unfold q₀; positivity) hD hnM
      (hDeg x).2 hJ hm1 hm0 (by rw [hkR]; exact ⟨hRate',hQU⟩) hNu
    have hW0 : forestPlantedVisibleWidth (active T.state.queue).length W
        (a.map (forestPlantedArrivalCount (V:=V) W))≠0 := by
      rw [hWidth]
      simp [F,active,hf]
    unfold forestPlantedTrueCountCost forestPlantedVisibleKernel
    rw [ite_eq_right hW0]
    change _≤C+A*forestPlantedParentHere F (fun x=>(degreeReal G x/D-1)^2)
    simpa only [forestPlantedParentHere,hf] using hBnd

#print axioms forest_planted_reach_cap_pays_actual_cost
end
end JSP960.CriticalQuery.FixedSample
