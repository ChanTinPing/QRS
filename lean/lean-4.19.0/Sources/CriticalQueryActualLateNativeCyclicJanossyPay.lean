module

public import CriticalQueryActualLateNativeCyclicCleanPacket
public import CriticalQueryActualLateNativeCyclicJanossyGoodAtom
public import CriticalQueryTrueResidualForestNativeCorePlantedSurplusSlice
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO Reference
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem native_failMass_eq_eventProb {X : Type*} [Fintype X] (P : FiniteLaw X) (A : X→Prop) :
    failMass P A=eventProb P (fun x=>¬A x) := by
  classical
  unfold failMass eventProb
  rw [sum_filter]
  apply sum_congr rfl
  intro a _
  by_cases ha : A a <;> simp [ha]

theorem native_eventProb_join_exact {X Y : Type*} [Fintype X] [Fintype Y]
    (P : FiniteLaw X) (Q : X→FiniteLaw Y) (A : X×Y→Prop) :
    eventProb (join P Q) A=pathMean P (fun x=>eventProb (Q x) (fun y=>A (x,y))) := by
  classical
  unfold eventProb pathMean
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  by_cases h : A (x,y) <;> simp [h,join]

set_option maxHeartbeats 3600000 in
theorem native_planted_cyclic_janossy_failure_paid
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : NoTriangle G) (K : Finset ℕ)
    (r n Δ B : ℕ) (hr : r≤Fintype.card V) (d : V)
    (L N η ν D₀ : ℝ) (hN : 0<N)
    (hLegal : L≤r) (hΔ : ∀x,(neighbors G x).card≤Δ)
    (hB : ∀x y,x≠y→(hostHits G x (neighbors G y)).card≤B)
    (hRoom : N+(n:ℝ)*Δ+L≤Fintype.card V)
    (hη : L^2/r≤η)
    (hVeto : ∀ w,NativeCyclicCleanPacket G K L w→
      ∀ S : Finset V,S.card=r→nativePacketSeed w⊆S→
      let T := forestCorePacketCursor r hr w
      let F := (forestPlantedTapeEnd G T n (forestPlantedEagerTape G T S n)).state
      active F.queue=[] →
      (1-ν)*Real.exp (-(∑ X,forestCoreNativeActivity G K r X))≤
        sliceMean F.unseen (r-F.processed.card)
          (forestSliceNoCore ((forestCoreCatalogLengths G K).filter (fun A=>A⊆F.unseen)))) :
    let a := forestCoreNativeActivity G K r
    let P := piLaw (fun C=>window (a C) (forest_core_native_activity_nonneg G K r C) 2)
    let f := fun w=>nativePacketSeed w
    let k := fun w=>r-(f w).card
    let reach := fun w=>sliceMean (univ\f w) (k w)
      (fun X=>if n<(forestPlantedReachSet G (f w∪X) (f w)).card then (1:ℝ) else 0)
    eventProb P (fun w=>¬NativeCyclicCleanPacket G K L w)+pathMean P reach≤D₀ →
    failMass (forestCorePlantedDecoratedTapeLaw G a (forest_core_native_activity_nonneg G K r) r hr n)
      (ForestCoreJanossyGood G K r hr n η ν)≤D₀+(n:ℝ)*((n:ℝ)*(B:ℝ)*((r:ℝ)/N)) := by
  classical
  intro a P f k reach hD
  let U := fun w=>(univ : Finset V)\f w
  let hk : ∀w,k w≤(U w).card := fun w=>by
    unfold U k
    rw [card_sdiff (subset_univ _),card_univ]
    exact Nat.sub_le_sub_right hr _
  let T := fun w=>forestCorePacketCursor r hr w
  let W := fun w=>retainedSliceLaw (U w) (k w) (hk w)
  let g := ForestCoreJanossyGood G K r hr n η ν
  let cost := (n:ℝ)*((n:ℝ)*(B:ℝ)*((r:ℝ)/N))
  have hCost : 0≤cost := by unfold cost; positivity
  have hT (w : ForestCorePacket V) : T w=forestPlantedCursor (f w) (k w) (hk w) := rfl
  have hU (w : ForestCorePacket V) : (T w).state.unseen=U w := by
    rw [hT]
    change univ\(f w).toList.toFinset=univ\f w
    simp
  have hW (w : ForestCorePacket V) : retainedSliceLaw (T w).state.unseen (T w).quota (T w).valid=W w := by
    apply eqLaw_of_mass
    funext X
    have hQt : (T w).quota=k w := rfl
    simp only [retainedSliceLaw,W,hU,hQt]
  have hRow (w : ForestCorePacket V) :
      eventProb (pathLaw (trueComponentKernel G (T w)) [] n) (fun t=>¬g (w,t))≤
      (if NativeCyclicCleanPacket G K L w then 0 else 1)+reach w+cost := by
    by_cases hw : NativeCyclicCleanPacket G K L w
    · have hr' : (f w).card≤r := by
        have hSize : ((f w).card:ℝ)≤L := hw.2.2.2.2
        exact Nat.cast_le.mp (hSize.trans hLegal)
      have hDg : N+(n:ℝ)*Δ≤((univ\f w).card:ℝ) := by
        rw [card_sdiff (subset_univ _),card_univ,Nat.cast_sub (card_le_univ (f w))]
        have hSize : ((f w).card:ℝ)≤L := hw.2.2.2.2
        linarith only [hSize,hRoom]
      let B₀ := forestCorePacketNonzero w
      have hbW : w=forestCorePacket01 B₀ := forest_nonzero_no_overflow_01 w hw.1
      have hOther := forest_planted_surplus_slice_on_small_reach G (f w) (k w)
        Δ B n n (hk w) hΔ hB N hN hDg
      rw [←forest_planted_eager_full_law G (T w) n,hW,native_eventProb_mapLaw_pullback]
      dsimp only at hOther
      rw [←pathMean_sliceLaw (univ\f w) (k w) (hk w)] at hOther
      change _≤(if NativeCyclicCleanPacket G K L w then 0 else 1)+
        sliceMean (U w) (k w) (fun X=>if n<(forestPlantedReachSet G (f w∪X) (f w)).card then (1:ℝ) else 0)+cost
      rw [←pathMean_sliceLaw (U w) (k w) (hk w), if_pos hw,zero_add]
      let R := fun X=>n<(forestPlantedReachSet G (f w∪X) (f w)).card
      let A := fun X=>anyError (fun hs=>forestPlantedSurplusAnswer G (canonicalHistory G (T w) hs)) n []
        (forestPlantedEagerTape G (T w) X n)
      let U₁ := fun X=>if R X then (1:ℝ) else 0
      let U₂ := fun X=>if ¬R X ∧ A X then (1:ℝ) else 0
      have hM : ((n:ℝ)*((n:ℝ)*(B:ℝ)*((k w:ℝ)/N)))≤cost := by
        unfold cost
        have hkR : (k w:ℝ)≤r := by exact_mod_cast (show k w≤r from Nat.sub_le _ _)
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hkR hN.le) (by positivity))
          (by positivity)
      have hS : pathMean (W w) U₂≤cost := by
        have hEq : (fun X=>if (forestPlantedReachSet G (f w∪X) (f w)).card≤n ∧
          anyError (fun hs=>forestPlantedSurplusAnswer G (canonicalHistory G
            (forestPlantedCursor (f w) (k w) (hk w)) hs)) n []
            (forestPlantedEagerTape G (forestPlantedCursor (f w) (k w) (hk w)) X n)
          then (1:ℝ) else 0)=U₂ := by
          funext X
          simp only [U₂,R,A,not_lt,←hT]
        change pathMean (W w) _≤_ at hOther
        rw [hEq] at hOther
        exact hOther.trans hM
      have hC : ∀ X∈(U w).powersetCard (k w),¬R X→¬A X→
          g (w,forestPlantedEagerTape G (T w) X n) := by
        intro X hX hReach hNo
        let S := f w∪X
        have hXE := mem_powersetCard.mp hX
        have hSS : (f w)⊆S := subset_union_left
        have hSc : S.card=r := by
          have hDis : Disjoint (f w) X := Finset.disjoint_left.mpr
            (fun x hx hxx=>(mem_sdiff.mp (hXE.1 hxx)).2 hx)
          unfold S
          rw [card_union_of_disjoint hDis,hXE.2]
          exact Nat.add_sub_of_le hr'
        have hAgree : X∩(T w).state.unseen=S∩(T w).state.unseen := by
          rw [hU]
          ext x
          have hh (hx : x∈X) : x∉f w := (mem_sdiff.mp (hXE.1 hx)).2
          by_cases hx : x∈X <;> simp [S,U,hx,hh]
        rw [forest_planted_eager_unseen G _ _ _ hAgree n]
        have hNo' : ¬anyError (fun hs=>forestPlantedSurplusAnswer G (canonicalHistory G (T w) hs)) n []
            (forestPlantedEagerTape G (T w) S n) := by
          rw [←forest_planted_eager_unseen G _ _ _ hAgree n]
          exact hNo
        have hReach' : (forestPlantedReachSet G S (f w)).card≤n := Nat.le_of_not_gt hReach
        have hη' : ((f w).card:ℝ)^2/r≤η := by
          have hh : ((f w).card:ℝ)^2≤L^2 := pow_le_pow_left₀ (by positivity) hw.2.2.2.2 2
          exact (div_le_div_of_nonneg_right hh (by positivity)).trans hη
        have hV := hVeto w hw S hSc hSS
        have hSize : ∀ x,(neighbors G x).card≤Δ+2 := fun x=>(hΔ x).trans (by omega)
        have hJ : B₀.biUnion id=f w := rfl
        rw [hbW]
        apply native_good_planted_atom_of_clean_trace G hTF r n Δ hr K B₀
          hw.2.1 hw.2.2.1 hw.2.2.2.1 S hSc (hJ.symm ▸ hSS) d hSize
          (hJ.symm ▸ hReach') η ν (hJ.symm ▸ hη')
        · simpa only [←hbW] using hNo'
        · have hQ : k w=(S∩((univ : Finset V)\f w)).card := by
            rw [←show (T w).state.unseen=(univ : Finset V)\f w from hU w,←hAgree,hU]
            exact (congrArg card (inter_eq_left.mpr hXE.1)).trans hXE.2 |>.symm
          let h := finalHistory n [] (forestPlantedEagerTape G (T w) S n)
          have hHist : ForestPlantedEagerHistory G (T w) S h :=
            forest_planted_eager_tape_history G (T w) S n [] (.nil)
          have hL' : h.length=n := by simp [h,length_finalHistory_ordinal]
          have hC : active (forestPlantedTapeEnd G (T w) n (forestPlantedEagerTape G (T w) S n)).state.queue=[] :=
            forest_planted_small_reach_finishes G (f w) S hSS (k w) (hk w) hQ
              (hT w ▸ hHist) (hL'.symm ▸ hReach')
          simpa only [←hbW] using hV hC
      have hP : eventProb (W w) ((fun t=>¬g (w,t)) ∘ fun X=>forestPlantedEagerTape G (T w) X n)≤
          pathMean (W w) U₁+pathMean (W w) U₂ := by
        unfold eventProb pathMean
        rw [←sum_add_distrib]
        apply sum_le_sum
        intro X _
        by_cases hX : X∈(U w).powersetCard (k w)
        · by_cases hR : R X <;> by_cases hA : A X
          · simp [U₁,U₂,hR,hA,(W w).nonneg X,Function.comp_apply]; split <;> simp [(W w).nonneg X]
          · simp [U₁,U₂,hR,hA,(W w).nonneg X,Function.comp_apply]; split <;> simp [(W w).nonneg X]
          · simp [U₁,U₂,hR,hA,(W w).nonneg X,Function.comp_apply]; split <;> simp [(W w).nonneg X]
          · simp [U₁,U₂,hR,hA,hC X hX hR hA,Function.comp_apply]
        · have h0 : (W w).mass X=0 := if_neg hX
          simp [h0]
      exact hP.trans (add_le_add_left hS _)
    · calc
        _ ≤ 1 := eventProb_le_one _ _
        _ ≤ _ := by
          rw [if_neg hw]
          have hM : 0≤reach w := by
            unfold reach sliceMean
            exact div_nonneg (sum_nonneg (fun x _=>by split <;> positivity)) (by positivity)
          linarith only [hM,hCost]
  have hAll := native_eventProb_join_exact P (fun w=>pathLaw (trueComponentKernel G (T w)) [] n)
    (fun z=>¬g z)
  rw [native_failMass_eq_eventProb]
  unfold forestCorePlantedDecoratedTapeLaw
  change eventProb (join P (fun w=>pathLaw (trueComponentKernel G (T w)) [] n)) (fun z=>¬g z)≤_
  rw [hAll]
  have hA :
      pathMean P (fun x=>eventProb (pathLaw (trueComponentKernel G (T x)) [] n) (fun y=>¬g (x,y)))≤
      pathMean P (fun w=>(if NativeCyclicCleanPacket G K L w then 0 else 1)+reach w+cost) := by
    unfold pathMean
    exact sum_le_sum (fun w _=>mul_le_mul_of_nonneg_left (hRow w) (P.nonneg w))
  have hB : pathMean P (fun w=>(if NativeCyclicCleanPacket G K L w then 0 else 1)+reach w+cost)=
      eventProb P (fun w=>¬NativeCyclicCleanPacket G K L w)+pathMean P reach+cost := by
    unfold pathMean eventProb
    simp only [mul_add,sum_add_distrib,←sum_mul,P.total,one_mul]
    congr 1
    congr 1
    apply sum_congr rfl
    intro w _
    by_cases hw : NativeCyclicCleanPacket G K L w <;> simp [hw]
  exact hA.trans (hB.le.trans (add_le_add_right hD _))

#print axioms native_planted_cyclic_janossy_failure_paid
end
end JSP960.CriticalQuery.FixedSample

