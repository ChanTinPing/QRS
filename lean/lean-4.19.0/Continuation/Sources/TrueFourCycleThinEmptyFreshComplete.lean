module

public import TrueFourCycleThinEmptyTicketBijection
public import TrueFourCycleThinTicketProduct
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Set JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

theorem off_thin_empty_rim_labels (G : Graph) (e : Edge) (he : e∈G.toFinset)
    (hSort : ∀ f∈G.toFinset,f.1<f.2) (m : ℕ) (hm : 0< m) (side : Bool)
    (R : ↥(offThinEmptyPortRims G e he hSort side m)) :
    let x := offThinEmptyAnchor e side
    let s := offThinEmptyStart e side
    let U := s::R.val
    R.val.length=m ∧ U.Chain' (OffThinPhysicalLink G x) ∧ R.val.getLast?.getD s=s ∧
      (∀ (i j : ℕ) (hi : i<U.length) (hj : j<U.length), i<j →
        ¬(i=0 ∧ j=m) → U[i]≠U[j]) ∧
      (∀ (j : ℕ) (hj : j<U.length), 0<j → j< m → U[j]∉({e.1,e.2}:Finset ℕ)) := by
  intro x s U
  let A := offThinEmptyPhysicalPort G e he hSort side
  have hR : R.val∈offThinPhysicalRimListRoster G A.x hSort m A.s A.t {e.1,e.2} := R.property
  obtain ⟨w,_,hW⟩ := Finset.mem_image.mp hR
  have hLen : R.val.length=m := by rw [←hW,List.length_map,off_fresh_tape_reached_length]
  have H := (off_thin_physical_rim_list_mem_iff G A.x hSort m hm A.s A.t _ R.val hLen).mp hR
  obtain ⟨hx,hs,ht⟩ := off_thin_empty_physical_port_labels G e he hSort side
  exact ⟨hLen,by simpa only [A,←ht,hx,hs,hLen,x,s,U] using H⟩

/-- Every fresh envelope at arm total at least three is admitted.
There is no nonnested or previous-type loss for the fresh third label. -/
theorem off_thin_empty_fresh_envelope_complete
    (N a b : ℕ) (G : Graph) (e : Edge) (he : e∈G.toFinset)
    (hSort : ∀ f∈G.toFinset,f.1<f.2) (hG : G.Sublist (physicalCompleteGraph N)) (hm : 3≤a+b)
    (q : OffThinEmptyEnvelopes N G e he hSort a b false) :
    ∃ z,OffThinEmptyTicketRepresents q z := by
  rcases q with ⟨side,R,τ⟩
  let x := offThinEmptyAnchor e side
  let s := offThinEmptyStart e side
  let T := liveProposals (physicalCompleteOffers N) G
  let I := R.val.dropLast
  let B := offNativePairFootprint e [] []
  let U := s::R.val
  have hE : e=edge x s := (off_thin_empty_port_edge e (hSort e he).le side).symm
  have hBEq : B={e.1,e.2} := by simp [B,offNativePairFootprint,offRawFaceVerts]
  have hB : B.card=2 := by
    have hNotMem : e.1∉({e.2}:Finset ℕ) := by
      simpa only [Finset.mem_singleton] using (hSort e he).ne
    rw [hBEq,Finset.card_insert_of_not_mem hNotMem,Finset.card_singleton]
  have hRoot : ({x,s}:Finset ℕ)⊆B := by
    rw [hBEq,hE]
    rcases le_total x s with h|h
    · simp only [edge_of_le h,Finset.Subset.refl]
    · rw [edge_comm x s,edge_of_le h,Finset.pair_comm]
  obtain ⟨hLen,hChain,hEnd,hRep,hBan⟩ := off_thin_empty_rim_labels G e he hSort (a+b) (by omega) side R
  have hT : R.val.getLast?=some s := by
    cases hLast : R.val.getLast? with
    | none => simp [List.getLast?_eq_none_iff.mp hLast] at hLen; omega
    | some t => simpa [hLast,s] using hEnd
  have hSplit : I++[s]=R.val := List.dropLast_append_getLast? s (by simp [hT])
  have hIL : I.length+1=a+b := by
    have H := congrArg List.length hSplit
    simpa [hLen] using H
  have hU : (s::I)++[s]=U := by change s::(I++[s])=s::R.val; rw [hSplit]
  have hRep' : ∀ i j (hi : i<((s::I)++[s]).length) (hj : j<((s::I)++[s]).length),i<j→
      ¬(i=0 ∧ j=I.length+1)→((s::I)++[s])[i]≠((s::I)++[s])[j] := by
    rw [hU,hIL]
    exact hRep
  have hBan' : ∀ j (hj : j<((s::I)++[s]).length),0<j→j<I.length+1→((s::I)++[s])[j]∉B := by
    rw [hU,hIL,hBEq]
    exact hBan
  obtain ⟨hND,hDisj⟩ := off_thin_masked_middle_nodup_disjoint s s B I hRep' hBan'
  have hDisj' : Disjoint B I.toFinset := by
    exact Finset.disjoint_left.mpr fun u hu hI =>
      Finset.disjoint_left.mp hDisj hu (by
        letI : DecidableEq ℕ := fun a b => Classical.propDecidable (a=b)
        exact List.mem_toFinset.mpr (by simpa using hI))
  obtain ⟨L,V,y,hL,hV,hYL,hYR,hCount,hJoin⟩ := off_thin_masked_split_footprint B s s I a b
    hIL (hRoot (by simp)) (hRoot (by simp)) hND hDisj'
  rw [hU] at hJoin
  have hUlen : U.length=a+b+1 := by simp [U,hLen]
  obtain ⟨W,W',hWL,hWR,_,_,hAw,hAv,_,_,hCut,hn,hOne⟩ :=
    off_thin_joined_graft_original_words N (a+b) G hG e [] [] x s s y none none U L V
      (Or.inl rfl) trivial trivial hE hE (fun _=>rfl) trivial trivial hYL hYR hJoin
      (by rwa [hL,hV]) (by simp [hL,hV]) (by rw [hUlen,hL,hV]) hChain
      (fun i j hi hj hij hNo=>hRep i j hi hj hij (by rw [hUlen] at hNo; omega)) hB
      (by rw [hL,hV]; exact hCount) hRoot hRoot (by simp) (by simp)
      (fun j hj h0 hlt=>by change U[j]∉B; rw [hBEq]; exact hBan j hj h0 (by omega))
  have hY : U[a]?=some y := by
    rw [hJoin,←hL]
    exact off_thin_joined_rim_centre s s y L V hYR
  have hPaint : offNativePairFootprint e W W'=({e.1,e.2}:Finset ℕ)∪I.toFinset := by
    have H := off_thin_joined_ban_eq e [] [] W W' x s s y L V I hWL hWR hYL hYR
      (by omega) (hU.trans hJoin) hRoot hRoot
    simpa only [List.nil_append,←hBEq] using H
  have hRow : (e,(W,W'),τ.val)∈offShortActualCompleteFreshTipRow T e W W' (edge x y).1 (edge x y).2 := by
    apply Finset.mem_map.mpr
    refine ⟨τ.val,?_ ,rfl⟩
    have H := τ.property
    unfold offThinEmptyRimTipSet at H
    change τ.val∈(offFreshIncidentOffers T (edge x (U[a]?.getD s)).1 (edge x (U[a]?.getD s)).2).filter _ at H
    rw [hY] at H
    change τ.val∈(offFreshIncidentOffers T (edge x y).1 (edge x y).2).filter
      (fun τ=>degreeGateThird (canonicalEdge (edge x y).1 (edge x y).2) τ∉offNativePairFootprint e W W')
    simpa only [Option.getD_some,decide_eq_false_iff_not,hPaint,I] using H
  refine ⟨(e,(W,W'),τ.val),L,V,y,W,W',hL,hV,hYL,hYR,hJoin,hWL,hWR,hAw,hAv,hn,hCut,?_,hRow,rfl⟩
  simpa only [List.nil_append,List.length_nil,Nat.add_zero,hL,hV] using hOne

/-- For the long fresh range the entire spectral tape by fresh
column product is the original ordered zero-common marked cell. -/
theorem off_thin_empty_fresh_card_exact
    (N d a b : ℕ) (G : Graph) (e : Edge) (base : Offer)
    (hSort : ∀ f∈G.toFinset,f.1<f.2) (he : e∈G.toFinset)
    (hN : e∈(physicalCompleteGraph N).toFinset.filter (fun f=>f∈G))
    (hG : G.Sublist (physicalCompleteGraph N)) (hm : 3≤a+b) (hd : a+b<d) :
    ((offThinEmptyCell N d a b G base false).filter (fun z=>z.1=e)).card=
      ∑ side : Bool,∑ R : ↥(offThinEmptyPortRims G e he hSort side (a+b)),
        (offThinEmptyRimTipSet N G e side a R.val false).card := by
  let E := off_thin_empty_actual_ticket_equiv N d a b G e base false hSort he hN (by omega) hd
  let I : OffThinEmptyTickets N G e he hSort a b false ≃ OffThinEmptyEnvelopes N G e he hSort a b false :=
    Equiv.ofBijective Subtype.val ⟨Subtype.val_injective,fun q=>
      ⟨⟨q,off_thin_empty_fresh_envelope_complete N a b G e he hSort hG hm q⟩,rfl⟩⟩
  rw [←Fintype.card_coe,←Fintype.card_congr E,Fintype.card_congr I]
  simp only [OffThinEmptyEnvelopes,Fintype.card_sigma,Fintype.card_coe]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
