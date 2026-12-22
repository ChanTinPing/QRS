module

public import CriticalQueryActualStencilLocalWeights
@[expose] public section

/-! The actual fixed-count host labels admit a joint positive stencil
bound: independent factors on the right need not be independent on the
real exploration. Roots, mixing suffixes and pinned short edges are all
tested against the literal ordered FIFO tape. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
noncomputable section
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

theorem one_literal_connector_per_birth {F : AbstractOrdinalFIFO}
    (P : V→FiniteLaw V) (c : I→LiteralConnectorSpec F V) (ok : ∀ i,LiteralConnectorGood P (c i))
    (hUnique : ∀ i j k,(c i).touches k→(c j).touches k→i=j)
    (d : V) (ls : List V) (Q : FiniteLaw V)
    (hSel : ∀ i,(c i).touches ls.length→
      pathMean Q (fun x=>(c i).value P d (ls++[x]))≤(c i).value P d ls) :
    pathMean Q (fun x=>∏ i,(c i).value P d (ls++[x]))≤∏ i,(c i).value P d ls := by
  classical
  have hn (s : List V) (i : I) : 0≤(c i).value P d s :=
    connector_state_value_nonneg P (c i).target 2 (c i).cost (by norm_num) (ok i).positive _
  by_cases H : ∃ i,(c i).touches ls.length
  · obtain ⟨i,hi⟩:=H
    apply positive_read_potential_one_step Q _ _ i (hn ls) (fun x=>hn (ls++[x])) ?_ (hSel i hi)
    intro x j hj
    exact literal_connector_value_notouched P (c j) (ok j) d ls x (fun hj'=>hj (hUnique j i _ hj' hi))
  · have hNot i : ¬(c i).touches ls.length := fun hi=>H ⟨i,hi⟩
    unfold pathMean
    apply (sum_le_sum (g:=fun x=>Q.mass x*(∏ i,(c i).value P d ls))
      (fun x _=>mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun i _=>hn (ls++[x]) i)
        (fun i _=>literal_connector_value_notouched P (c i) (ok i) d ls x (hNot i))) (Q.nonneg x))).trans_eq
    rw [←sum_mul,Q.total,one_mul]

theorem length_finalHistory_ordinal {Z : Type*} (n : ℕ) (h : List Z) (a : Path Z n) :
    (finalHistory n h a).length=h.length+n := by
  induction n generalizing h with
  | zero => simp [finalHistory]
  | succ n ih =>
    rw [finalHistory,ih,List.length_cons]
    omega

theorem literal_stencil_test_supported_count_script
    (G : SimpleGraph V) [DecidableRel G.Adj] (Wh : FixedRawHostWindow G)
    (T : CanonicalCursor V) (W : ℕ) (d : V)
    (h : List (IntegerAction W×OrderedArrival W V)) (n : ℕ) (a : Path (IntegerAction W) n)
    (hL : PairReplayLedger G T W d Wh.r Wh.cap h)
    (hLen : h.length+n≤Wh.K)
    (hAct : ordinalCountScriptGood Wh.cap n (h.map Prod.fst) a)
    (hHalfRoot : 2*(Wh.K*Wh.Δ+Wh.K)≤Fintype.card V)
    (hHalfChild : ∀ x,2*(Wh.K*Wh.B+Wh.K+Wh.cap)≤(neighbors G x).card)
    (c : I→LiteralConnectorSpec (ordinalFromCounts (finalHistory n (h.map Prod.fst) a)) V)
    (ok : ∀ i,LiteralConnectorGood (ordinaryNeighborLaw G Wh.nonemptyRow) (c i))
    (hUnique : ∀ i j k,(c i).touches k→(c j).touches k→i=j)
    (hWaiting : ∀ i,(chronologicalOrderedBirths h).length≤(c i).anchor) :
    probability (orderedFixedReferenceCounts G T W n h a)
      (fun y=>∀ i,(c i).register d (chronologicalOrderedBirths (finalHistory n h (zipCountLabels n a y)))=
        .active 0 (c i).target)≤∏ i,(c i).cost := by
  classical
  let whole := finalHistory n (h.map Prod.fst) a
  let F := ordinalFromCounts whole
  let P := ordinaryNeighborLaw G Wh.nonemptyRow
  let Q := orderedFixedReferenceCounts G T W n h a
  let labs := fun y=>chronologicalOrderedBirths (finalHistory n h (zipCountLabels n a y))
  let Φ := fun ls=>∏ i,(c i).value P d ls
  have hWhole : whole.length≤Wh.K := by
    simpa only [whole,length_finalHistory_ordinal,List.length_map] using hLen
  have hRow (past : List (IntegerAction W×OrderedArrival W V)) (b : IntegerAction W)
      (hPast : PairReplayLedger G T W d Wh.r Wh.cap past)
      (hScript : ∃ f,whole=f++b::past.map Prod.fst)
      (_ : ordinalCountActionGood (ordinalFromCounts (past.map Prod.fst)) Wh.cap b) :
      LiteralExposureAt G T W Φ past b := by
    obtain ⟨future,hTime⟩:=hScript
    have hPastLen : past.length≤Wh.K := by
      rw [hTime,List.length_append,List.length_cons,List.length_map] at hWhole
      omega
    let C := orderedFineCursor G T W past
    let A := ordinalFromCounts (past.map Prod.fst)
    cases ha : canonicalArrival C with
    | inactive =>
      change LiteralExposureAt G T W Φ past b
      have ha' : canonicalArrival (orderedFineCursor G T W past)=.inactive := ha
      cases b <;> simp [LiteralExposureAt,ha']
    | root U hU =>
      have ha' : canonicalArrival (orderedFineCursor G T W past)=.root U hU := ha
      cases b with
      | some m => simp [LiteralExposureAt,ha']
      | none =>
        simp only [LiteralExposureAt,ha']
        let ls := chronologicalOrderedBirths past
        have hA : A.known=ls.length := hPast.aligned.1
        have hp : F.parent ls.length=none := by
          change (ordinalFromCounts whole).parent ls.length=none
          rw [hTime]
          exact ordinal_root_parent_none_in_frozen_script _ _ _ hA.symm
        have hU' : U=C.state.unseen := canonical_root_action_pool C U hU ha
        have hAtom (x : V) : (uniformRootLaw U hU).mass x≤2/(Fintype.card V:ℝ) := by
          subst U
          exact literal_stencil_root_atom_at_feasible_row G Wh T W d past hPast hPastLen hHalfRoot hU x
        apply one_literal_connector_per_birth P c ok hUnique d ls (uniformRootLaw U hU)
        intro i hi
        rcases hi with ⟨hRT,hAT⟩|⟨j,hj⟩
        · exact literal_connector_value_sample_root P (c i) (ok i) d ls hAT hRT U hU hAtom
        · have hBad := (c i).chain.parent j
          rw [hj,hp] at hBad
          cases hBad
    | pop x U k hk =>
      have ha' : canonicalArrival (orderedFineCursor G T W past)=.pop x U k hk := ha
      cases b with
      | none => simp [LiteralExposureAt,ha']
      | some m =>
        simp only [LiteralExposureAt,ha']
        intro B hB used hSub hDebt hUse
        let ls := chronologicalOrderedBirths past++used
        obtain ⟨xs,hQ⟩:=canonical_pop_action_parent C x U k hk ha
        have hu : U=C.state.unseen := canonical_pop_action_pool C x U k hk ha
        have hRatio : B⊆neighbors G x ∧ (neighbors G x).card≤2*B.card := by
          apply literal_stencil_child_available_ratio G Wh T W d past hPast hPastLen x xs hQ B used.length
          · have hh : m.val≤Wh.cap := ‹ordinalCountActionGood (ordinalFromCounts (past.map Prod.fst)) Wh.cap (some m)›.2
            exact hUse.le.trans hh
          · simpa only [hu] using hSub
          · simpa only [hu] using hDebt
          · exact hHalfChild x
        have hAL : A.known=(chronologicalOrderedBirths past).length := hPast.aligned.1
        have hi : ls.length∈ordinalBirthIndices A (some m) := by
          apply (ordinal_birth_indices_interval _ _ _).mpr
          change A.known≤ls.length ∧ ls.length<A.known+m.val
          simp only [ls,List.length_append,hAL]
          omega
        have hOld := (ordinal_birth_indices_interval _ _ _).mp hi
        have hp : F.parent ls.length=A.queue.head? := by
          change (ordinalFromCounts whole).parent ls.length=_
          rw [hTime,ordinal_parent_of_already_born_persists (some m::past.map Prod.fst) future _ hOld.2]
          exact ordinal_birth_parent_exact _ _ _ hi
        have hNonRoot : A.queue.head?≠none := by
          intro hN
          have H := hPast.aligned.2
          change A.queue.map (fun i=>(chronologicalOrderedBirths past).getD i d)=active C.state.queue at H
          cases hT : A.queue with
          | nil => simp [hT,active,hQ] at H
          | cons x xs => simp [hT] at hN
        change pathMean (uniformRootLaw B hB) (fun y=>Φ (ls++[y]))≤Φ ls
        apply one_literal_connector_per_birth P c ok hUnique d ls (uniformRootLaw B hB)
        intro i hI
        rcases hI with ⟨hRt,hAnchor⟩|⟨j,hj⟩
        · have bh := (ok i).rootParent hRt
          rw [hAnchor,hp] at bh
          exact (hNonRoot bh).elim
        · have hP : ls.getD ((c i).chain.vertex j.castSucc) d=x := by
            apply ordinal_stencil_child_parent_matches_real_label T W d past future m x U k hk ha
              hPast.aligned used hUse _ _ hj
            rw [←hTime]
            exact (c i).chain.parent j
          exact literal_connector_value_sample_child G Wh.nonemptyRow (c i) (ok i) d ls
            x B hB hRatio.1 (by exact_mod_cast hRatio.2) j hj hP
  have hBudget : pathMean Q (fun y=>Φ (labs y))≤1 := by
    have H := literal_exposure_along_good_script G Wh T W d 0
      (fun x=>Nat.cast_nonneg _) Φ whole hRow n h a rfl hAct hL hLen
    apply H.trans_eq
    simp only [Φ,LiteralConnectorSpec.value,literal_connector_register_waiting _ _ _ (hWaiting _),connectorStateValue]
    simp
  let b := ∏ i,(c i).cost
  have hb : 0≤b := prod_nonneg (fun i _=>(ok i).positive.le)
  have hPhi (y) : 0≤Φ (labs y) := prod_nonneg (fun i _=>
    connector_state_value_nonneg P (c i).target 2 (c i).cost (by norm_num) (ok i).positive _)
  have hEvent (y) (hy : ∀ i,(c i).register d (labs y)=.active 0 (c i).target) :
      b*Φ (labs y)=1 := by
    change (∏ i,(c i).cost)*(∏ i,(c i).value P d (labs y))=1
    rw [←prod_mul_distrib]
    have hh (i : I) : (c i).cost*(c i).value P d (labs y)=1 := by
      simp only [LiteralConnectorSpec.value,hy i,connectorStateValue,connector_terminal,ite_eq_left True.intro]
      field_simp [(ok i).positive.ne']
    simp [hh]
  calc
    _≤b*pathMean Q (fun y=>Φ (labs y)) := by
      rw [probability_eq_pathMean_indicator]
      unfold pathMean
      rw [mul_sum]
      apply sum_le_sum
      intro y _
      rw [mul_left_comm]
      by_cases hI : ∀ i,(c i).register d (labs y)=.active 0 (c i).target
      · have hf : ∀ i,(c i).register d (chronologicalOrderedBirths
          (finalHistory n h (zipCountLabels n a y)))=.active 0 (c i).target := hI
        simp only [ite_eq_left hf,hEvent y hI]
        exact le_rfl
      · have hf : ¬∀ i,(c i).register d (chronologicalOrderedBirths
          (finalHistory n h (zipCountLabels n a y)))=.active 0 (c i).target := hI
        simp only [ite_eq_right hf,mul_zero]
        exact mul_nonneg (Q.nonneg y) (mul_nonneg hb (hPhi y))
    _≤_ := (mul_le_mul_of_nonneg_left hBudget hb).trans_eq (mul_one _)

#print axioms literal_stencil_test_supported_count_script
end
end JSP960.CriticalQuery.FixedSample
