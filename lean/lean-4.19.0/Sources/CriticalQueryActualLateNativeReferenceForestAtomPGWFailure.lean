module

public import CriticalQueryActualLateNativeReferenceForestAtomPGWFrame
public import CriticalQueryActualLateNativeReferenceForestAtomPGWStop
public import CriticalQueryActualLateNativeReferenceForestAtomPGWSeedTail
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Reference
open scoped Classical
noncomputable section

theorem native_pgw_event_or_le {X : Type*} [Fintype X] (P : FiniteLaw X) (A B : X→Prop) :
    eventProb P (fun x=>A x∨B x)≤eventProb P A+eventProb P B := by
  unfold eventProb
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro x _
  by_cases hA : A x <;> by_cases hB : B x <;> simp [hA,hB,P.nonneg]

theorem native_pgw_event_random_apply {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (P : FiniteLaw X) (K : X→FiniteLaw Y) (E : Y→Prop) :
    eventProb (applyFiniteRandomKernel P K) E=pathMean P (fun x=>eventProb (K x) E) := by
  unfold applyFiniteRandomKernel
  rw [native_eventProb_mapLaw_pullback,native_eventProb_join_exact]
  rfl

theorem native_pgw_event_mono_on_positive {X : Type*} [Fintype X] (P : FiniteLaw X) (A B : X→Prop)
    (h : ∀ x,0<P.mass x→ A x→B x) : eventProb P A≤eventProb P B := by
  unfold eventProb
  apply sum_le_sum
  intro x _
  by_cases hp : 0<P.mass x
  · by_cases ha : A x
    · simp [ha,h x hp ha]
    · by_cases hb : B x <;> simp [ha,hb,P.nonneg]
  · have hz : P.mass x=0 := le_antisymm (le_of_not_gt hp) (P.nonneg _)
    simp [hz]

private theorem native_pgw_expect_const {X : Type*} [Fintype X] (P : FiniteLaw X) (a : ℝ) :
    pathMean P (fun _=>a)=a := by unfold pathMean; rw [←sum_mul,P.total,one_mul]

private theorem native_pgw_expect_add {X : Type*} [Fintype X] (P : FiniteLaw X) (f g : X→ℝ) :
    pathMean P (fun x=>f x+g x)=pathMean P f+pathMean P g := by
  simp only [pathMean,mul_add,sum_add_distrib]

theorem native_cyclic_seed_illegal (r L T : ℕ) (hT : 0<T) (hr : T≤r) (μ : ℝ)
    (hμ : 0≤μ) (hμ1 : μ<1) :
    eventProb (nativeCyclicCanonicalCountLaw r L μ hμ)
      (fun u=>¬nativeCyclicCanonicalSeedLegal u T)≤
      (1/(2*(1-μ)))/(r:ℝ)+(1/(2*(1-μ)))/(T:ℝ) := by
  let P := nativeCyclicCanonicalCountLaw r L μ hμ
  let A := fun w : Fin L→Option (Fin r)=>∃ i,w i=none
  let B := fun w : Fin L→Option (Fin r)=>T<(nativeCyclicCanonicalSeedList w).sum
  have hMono : eventProb P (fun u=>¬nativeCyclicCanonicalSeedLegal u T) ≤
      eventProb P (fun u=>A u∨B u) := by
    apply eventProb_mono
    intro u h
    by_contra! he
    exact h ⟨fun i hi=>he.1 ⟨i,hi⟩,(le_of_not_gt he.2).trans hr,le_of_not_gt he.2⟩
  have hB := finite_predictable_markov P B (fun u=>((nativeCyclicCanonicalSeedList u).sum:ℝ))
    (T:ℝ) (by exact_mod_cast hT) (fun _=>Nat.cast_nonneg _) (fun u h=>by
      change T<(nativeCyclicCanonicalSeedList u).sum at h
      exact Nat.cast_le.mpr h.le)
  have hB' : eventProb P B≤(1/(2*(1-μ)))/(T:ℝ) := hB.trans
    (div_le_div_of_nonneg_right (native_cyclic_seed_mean r L μ hμ hμ1) (by positivity))
  exact hMono.trans ((native_pgw_event_or_le P A B).trans (add_le_add
    (native_cyclic_seed_window_overflow r L (hT.trans_le hr) μ hμ hμ1) hB'))

theorem native_cyclic_canonical_pgw_failure (r W T L : ℕ) (hT : 0<T) (hr : T≤r) (μ : ℝ)
    (hμ : 0≤μ) (hμ1 : μ<1) :
    eventProb (nativeCyclicCanonicalPgwWithFailure r W T L μ hμ) (fun x=>x=none)≤
      (1/(2*(1-μ)))/(r:ℝ)+(1/(2*(1-μ)))/(T:ℝ)+
      ((1/(2*(1-μ)))/((1-μ)*(T:ℝ))+(T:ℝ)*(μ/((W:ℝ)+2))) := by
  let P := nativeCyclicCanonicalCountLaw r L μ hμ
  let legal := fun u : Fin L→Option (Fin r)=>nativeCyclicCanonicalSeedLegal u T
  let Q := fun u : Fin L→Option (Fin r)=>
    pathLaw (forestPlantedVisibleKernel (nativeCyclicCanonicalSeedList u).sum W μ hμ) [] T
  let J (u : Fin L→Option (Fin r)) := fun w : Path (Option (Fin (W+3))) T=>
      if nativeCyclicCanonicalForestLegal r W T (nativeCyclicCanonicalSeedList u).sum w then
        mapLaw (forestPlantedCoreCanvasRelabel (forestPlantedCoreCanvas r W T
          (nativeCyclicCanonicalSeedPairs 0 (nativeCyclicCanonicalSeedList u))
          (nativeCyclicCanonicalSeedList u).sum w)) nativeCyclicCanvasOptionKey
      else dummy none
  let K := fun u=>if legal u then applyFiniteRandomKernel (Q u) (J u) else dummy none
  have hEq : nativeCyclicCanonicalPgwWithFailure r W T L μ hμ=applyFiniteRandomKernel P K := rfl
  rw [hEq,native_pgw_event_random_apply]
  have hLocal (u : Fin L→Option (Fin r)) :
    eventProb (K u) (fun x=>x=none)≤(if ¬legal u then (1:ℝ) else 0)+
      ((nativeCyclicCanonicalSeedList u).sum:ℝ)/((1-μ)*(T:ℝ))+(T:ℝ)*(μ/((W:ℝ)+2)) := by
    by_cases hS : legal u
    · rw [show K u=applyFiniteRandomKernel (Q u) (J u) by simp [K,hS],native_pgw_event_random_apply]
      simp only [not_true_eq_false,ite_false,zero_add,hS]
      let F := fun w : Path (Option (Fin (W+3))) T=>
        0<forestPlantedVisibleWidth (nativeCyclicCanonicalSeedList u).sum W (finalHistory T [] w)
      let O := nativePGWTapeOverflow W T
      have hPT : pathMean (Q u) (fun w=>eventProb (J u w) (fun x=>x=none)) ≤
          eventProb (Q u) (fun w=>F w∨O w) := by
        unfold pathMean
        conv_rhs => unfold eventProb
        apply sum_le_sum
        intro w _
        by_cases hp : 0<(Q u).mass w
        · by_cases hW : F w∨O w
          · simp only [ite_eq_left hW]
            simpa only [mul_one] using mul_le_mul_of_nonneg_left
              (eventProb_le_one (J u w) (fun x=>x=none)) hp.le
          · obtain ⟨hF,hO⟩ := not_or.mp hW
            have hl := native_pgw_forest_legal_of_closed r _ W T hr μ hμ w hp hO (Nat.eq_zero_of_not_pos hF)
            have he := hl.2.2.1
            have hNo : eventProb (J u w) (fun x=>x=none)=0 := by
              unfold J
              rw [ite_eq_left hl,native_eventProb_mapLaw_pullback]
              unfold forestPlantedCoreCanvasRelabel
              rw [native_eventProb_mapLaw_pullback]
              unfold eventProb
              exact sum_eq_zero fun e _=>by
                simp [Function.comp_def,forestPlantedCoreCanvas,he,nativeCanvasLift,forestPlantedCoreCanvasPerm,
                  nativeCyclicCanvasOptionKey]
            simp [hW,hNo]
        · have hz : (Q u).mass w=0 := le_antisymm (le_of_not_gt hp) ((Q u).nonneg w)
          simp [hz]
      exact hPT.trans ((native_pgw_event_or_le (Q u) F O).trans (add_le_add
        (native_pgw_unfinished_tail _ W T μ hμ hμ1 hT)
        (native_pgw_overflow_tail _ W T μ hμ [])))
    · simp [K,hS,eventProb,dummy]
      have hD : (0:ℝ)≤(1-μ)*(T:ℝ) := mul_nonneg (sub_nonneg.mpr hμ1.le) (Nat.cast_nonneg _)
      have hM : 0≤((nativeCyclicCanonicalSeedList u).sum:ℝ)/((1-μ)*(T:ℝ)) :=
        div_nonneg (Nat.cast_nonneg _) hD
      have hP : 0≤(T:ℝ)*(μ/((W:ℝ)+2)) := by positivity
      push_cast at hM
      linarith only [hM,hP]
  refine (sum_le_sum (fun u _=>mul_le_mul_of_nonneg_left (hLocal u) (P.nonneg u)) :
    pathMean P _≤pathMean P _).trans ?_
  change pathMean P (fun u=>(if ¬legal u then (1:ℝ) else 0)+
    ((nativeCyclicCanonicalSeedList u).sum:ℝ)/((1-μ)*(T:ℝ))+(T:ℝ)*(μ/((W:ℝ)+2)))≤_
  rw [native_pgw_expect_add,native_pgw_expect_add,native_pgw_expect_const]
  have hE : pathMean P (fun u=>if ¬legal u then (1:ℝ) else 0)≤
      (1/(2*(1-μ)))/(r:ℝ)+(1/(2*(1-μ)))/(T:ℝ) := by
    have h := native_cyclic_seed_illegal r L T hT hr μ hμ hμ1
    refine le_trans (le_of_eq ?_) h
    unfold pathMean eventProb
    apply sum_congr rfl
    intro x _
    by_cases hh : nativeCyclicCanonicalSeedLegal x T <;> simp [hh,legal,P]
  have hDiv : pathMean P (fun u=>((nativeCyclicCanonicalSeedList u).sum:ℝ)/((1-μ)*(T:ℝ)))≤
     (1/(2*(1-μ)))/((1-μ)*(T:ℝ)) := by
    unfold pathMean
    simp only [←mul_div_assoc,←sum_div]
    exact div_le_div_of_nonneg_right (native_cyclic_seed_mean r L μ hμ hμ1)
      (show 0≤(1-μ)*(T:ℝ) from mul_nonneg (sub_nonneg.mpr hμ1.le) (Nat.cast_nonneg _))
  linarith only [hE,hDiv]

#print axioms native_cyclic_canonical_pgw_failure
end
end JSP960.CriticalQuery.FixedSample
