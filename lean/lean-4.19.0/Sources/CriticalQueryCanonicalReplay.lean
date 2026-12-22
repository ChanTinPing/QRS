module

public import CriticalQueryCanonicalAtoms
@[expose] public section

/-!
# Feasible canonical atoms have a genuine fixed retained-sample replay
The whole chronology matches one retained set, not a different sample
chosen for each batch. Root feasibility is checked in the same sample.
-/
namespace JSP960.CriticalQuery.FixedSample
open Finset FIFO Predictable
noncomputable section
variable {V : Type*} [DecidableEq V]

def finalCanonical (G : SimpleGraph V) [DecidableRel G.Adj] :
    CanonicalCursor V→List (Observation V)→CanonicalCursor V
  | T,[] => T
  | T,y::ys=> finalCanonical G (canonicalAdvance G T (fifoArrival y)) ys

theorem eagerWeight_one_nonneg (ys : List (Observation V)) (S : Finset V) :
    0≤eagerWeight (fun _=>(1:ℝ)) ys S := by
  induction ys generalizing S with
  | nil => simp [eagerWeight]
  | cons y ys ih =>
    cases y with
    | batch B H =>
      simp only [eagerWeight]
      split
      · exact ih _
      · exact le_rfl
    | restart x =>
      simp only [eagerWeight]
      split
      · exact mul_nonneg (by positivity) (ih _)
      · exact le_rfl

theorem feasible_positive_weight (U : Finset V) (k : ℕ) (ys : List (Observation V))
    (h : feasible U k ys) :
    0<lazyWeight (fun _=>(1:ℝ)) U k ys := by
  induction ys generalizing U k with
  | nil =>
    simp only [feasible] at h
    rw [lazyWeight,sliceMean_one _ _ h]
    norm_num
  | cons y ys ih =>
    cases y with
    | batch B H =>
      simp only [feasible] at h
      obtain ⟨hB,hH,hC,hU,hR,hT⟩ := h
      rw [lazyWeight]
      apply mul_pos _ (ih _ _ hT)
      exact div_pos (by simpa only [card_powersetCard] using
        (Nat.cast_pos.mpr (Nat.choose_pos hR) : (0:ℝ)<(((U\B).card.choose (k-H.card)):ℝ)))
        (by simpa only [card_powersetCard] using
        (Nat.cast_pos.mpr (Nat.choose_pos hU) : (0:ℝ)<((U.card.choose k):ℝ)))
    | restart x =>
      cases k with
      | zero => simp [feasible] at h
      | succ k =>
        simp only [feasible] at h
        obtain ⟨hx,hR,hT⟩ := h
        rw [lazyWeight]
        exact mul_pos (one_div_pos.mpr (Nat.cast_pos.mpr (card_pos.mpr ⟨x,hx⟩))) (ih _ _ hT)

theorem feasible_has_eager_sample (U : Finset V) (k : ℕ) (ys : List (Observation V))
    (h : feasible U k ys) :
    ∃ S∈U.powersetCard k,0<eagerWeight (fun _=>(1:ℝ)) ys S := by
  have hh := feasible_positive_weight U k ys h
  rw [←eager_eq_lazy _ _ _ _ h,sliceMean] at hh
  by_contra! hn
  have he : (∑ S∈U.powersetCard k,eagerWeight (fun _=>(1:ℝ)) ys S)=0 := by
    exact sum_eq_zero fun S hS=>le_antisymm (hn _ hS) (eagerWeight_one_nonneg ys S)
  rw [he,zero_div] at hh
  exact lt_irrefl _ hh

theorem canonical_replay_eager (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (T : CanonicalCursor V) (ys : List (Observation V))
    (hTrace : canonicalTrace G T ys) (hT : liveInvariant G S T.state)
    (hQ : T.quota=(S∩T.state.unseen).card)
    (hAtom : 0<eagerWeight (fun _=>(1:ℝ)) ys (S∩T.state.unseen)) :
    TrueBFSRun G S T.state ys (finalCanonical G T ys).state := by
  induction ys generalizing T with
  | nil => exact .nil _
  | cons y ys ih =>
    let T' := canonicalAdvance G T (fifoArrival y)
    have ht1 : modeConsistent G T y := hTrace.1
    have ht2 : canonicalTrace G T' ys := hTrace.2
    have hFirst : TrueBFSStep G S T.state y T'.state ∧
        T'.quota=(S∩T'.state.unseen).card ∧
        0<eagerWeight (fun _=>(1:ℝ)) ys (S∩T'.state.unseen) := by
      cases y with
      | batch B H =>
        obtain ⟨x,old,hX,rfl⟩ := ht1
        simp only [eagerWeight] at hAtom
        let B := hostHits G x T.state.unseen
        have hBU : B⊆T.state.unseen := filter_subset _ _
        have hH : (S∩T.state.unseen)∩B=H := by
          by_contra! h
          rw [ite_eq_right h] at hAtom
          exact lt_irrefl _ hAtom
        have hD : children G x T.state.unseen S=H := by
          change S∩B=_
          rw [←hH]
          ext z
          simp only [mem_inter]
          exact ⟨fun h=>⟨⟨h.1,hBU h.2⟩,h.2⟩,fun h=>⟨h.1.1,h.2⟩⟩
        have hr := canonical_observed_pop G S T hQ x old hX
        simp only [hD] at hr
        refine ⟨hr.2.1,hr.2.2,?_⟩
        have hNew : T'.state.unseen=T.state.unseen\B := by
          have hCap : H⊆B ∧ H.card≤T.quota ∧ T.quota-H.card≤(T.state.unseen\B).card := by
            refine ⟨?_,?_,?_⟩
            · rw [←hH]; exact inter_subset_right
            · rw [hQ,←hH]; exact card_le_card inter_subset_left
            · rw [hQ,←hH]
              have hh := intersection_quota_batch S T.state.unseen B hBU
              have he : (S∩T.state.unseen)∩B=S∩B := by
                ext z
                simp only [mem_inter]
                exact ⟨fun h=>⟨h.1.1,h.2⟩,fun h=>⟨⟨h.1,hBU h.2⟩,h.2⟩⟩
              rw [he,←hh]
              exact card_le_card inter_subset_right
          have hc : H⊆hostHits G x T.state.unseen ∧ H.card≤T.quota ∧
              T.quota-H.card≤(T.state.unseen\hostHits G x T.state.unseen).card := hCap
          simp [T',fifoArrival,canonicalAdvance,hX,hc,actualPop,B]
        have he : S∩(T.state.unseen\B)=(S∩T.state.unseen)\B := by
          ext z
          simp only [mem_sdiff,mem_inter]
          tauto
        rw [hNew,he]
        have hH' : (S∩T.state.unseen)∩hostHits G x T.state.unseen=H := hH
        simpa only [B,ite_eq_left hH'] using hAtom
      | restart x =>
        have hE : T.state.queue.current=[] := ht1
        have hE' : active T.state.queue=[] := by simp [active,hE,hT.2.2.2.2.2.2.2 hE]
        simp only [eagerWeight] at hAtom
        have hx : x∈S∩T.state.unseen := by
          by_cases h : x∈S∩T.state.unseen
          · exact h
          · rw [ite_eq_right h] at hAtom
            exact (lt_irrefl _ hAtom).elim
        have hr := canonical_observed_root G S T hT hQ x hx hE'
        refine ⟨hr.2.1,hr.2.2,?_⟩
        have hNew : T'.state.unseen=T.state.unseen.erase x := by
          have hOn : x∈T.state.unseen ∧ 0<T.quota ∧ T.quota-1≤(T.state.unseen.erase x).card := by
            refine ⟨(mem_inter.mp hx).2,?_,?_⟩
            · rw [hQ]; exact card_pos.mpr ⟨x,hx⟩
            · rw [hQ,←intersection_quota_restart S T.state.unseen x hx]
              exact card_le_card inter_subset_right
          simp only [T',fifoArrival,canonicalAdvance,hE,dite_eq_left hOn,actualRestart]
        rw [hNew]
        have he : S∩T.state.unseen.erase x=(S∩T.state.unseen).erase x := by
          ext z
          simp only [mem_inter,mem_erase]
          tauto
        rw [he]
        rw [ite_eq_left hx] at hAtom
        exact pos_of_mul_pos_right hAtom (by positivity)
    exact .cons _ _ _ y ys hFirst.1 (ih T' ht2 (hFirst.1.invariant G S hT) hFirst.2.1 hFirst.2.2)

theorem initial_canonical_genuine_replay (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finset V) (r : ℕ) (hr : r≤P.card) (ys : List (Observation V))
    (hTrace : canonicalTrace G (initCanonical P r hr) ys) (h : feasible P r ys) :
    ∃ S∈P.powersetCard r,TrueBFSRun G S (initialState P) ys
      (finalCanonical G (initCanonical P r hr) ys).state := by
  obtain ⟨S,hm,hA⟩ := feasible_has_eager_sample P r ys h
  obtain ⟨hS,hSr⟩ := mem_powersetCard.mp hm
  have hIn : S∩P=S := inter_eq_left.mpr hS
  refine ⟨S,hm,canonical_replay_eager G S (initCanonical P r hr) ys hTrace
    (initial_invariant G P S hS) ?_ ?_⟩
  · change r=(S∩P).card
    rw [hIn,hSr]
  · change 0<eagerWeight (fun _=>1) ys (S∩P)
    rwa [hIn]

#print axioms initial_canonical_genuine_replay
end
end JSP960.CriticalQuery.FixedSample
