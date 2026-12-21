module

public import TrueFourCycleThinFreshTicketBijection
public import TrueFourCycleThinOldWordFibre
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Set JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- The zero-common fresh and old marks use the very same physical
closed rim. The Boolean here selects the tip family, not an arm. -/
def offThinEmptyCell (N d a b : ℕ) (G : Graph) (base : Offer) (old : Bool) :
    Finset DegreeGateHostMarkedObject :=
  let A := degreeGateNativeMarkedSector N d a b 0 G
  (A.attach.filter fun z=>offNativeSelectedMarkedSector N d a b 0 (a+b+1) G base z=
    if old then .returnOld else .returnShort).map ⟨Subtype.val,Subtype.val_injective⟩

theorem off_thin_empty_cell_mem (N d a b : ℕ) (G : Graph) (base : Offer)
    (old : Bool) (z : DegreeGateHostMarkedObject) :
    z∈offThinEmptyCell N d a b G base old ↔
      ∃ hZ : z∈degreeGateNativeMarkedSector N d a b 0 G,
        offNativeSelectedMarkedSector N d a b 0 (a+b+1) G base ⟨z,hZ⟩=
          if old then .returnOld else .returnShort := by
  constructor
  · intro hz
    obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp hz
    exact ⟨w.property,(Finset.mem_filter.mp hw).2⟩
  · rintro ⟨hZ,hTag⟩
    exact Finset.mem_map.mpr ⟨⟨z,hZ⟩,Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,hTag⟩,rfl⟩

theorem off_thin_empty_native_word_ne (N d a b : ℕ) (G : Graph)
    (z : DegreeGateHostMarkedObject) (hZ : z∈degreeGateNativeMarkedSector N d a b 0 G) :
    z.2.1.1≠z.2.1.2 := by
  obtain ⟨e,he,hX⟩ := Finset.mem_biUnion.mp hZ
  obtain ⟨⟨u,v⟩,hPair,hObj⟩ := Finset.mem_image.mp hX
  obtain ⟨_,hNe,hMark,_,_,_⟩ := Finset.mem_filter.mp hPair
  intro h
  have hWL : u.1=z.2.1.1 := congrArg (fun z : DegreeGateHostMarkedObject=>z.2.1.1) hObj
  have hWR : v.1=z.2.1.2 := congrArg (fun z : DegreeGateHostMarkedObject=>z.2.1.2) hObj
  exact hNe (Prod.ext (hWL.trans (h.trans hWR.symm)) hMark)

theorem off_thin_empty_cell_zero (N d : ℕ) (G : Graph) (base : Offer) (old : Bool) :
    offThinEmptyCell N d 0 0 G base old=∅ := by
  apply Finset.eq_empty_iff_forall_not_mem.mpr
  intro z hz
  obtain ⟨hZ,hTag⟩ := (off_thin_empty_cell_mem N d 0 0 G base old z).mp hz
  have hRet : let q := offNativeSelectedMarkedSector N d 0 0 0 1 G base ⟨z,hZ⟩
      q=.returnOld ∨ q=.returnShort ∨ q=.returnLong := by
    cases old <;> simp_all
  obtain ⟨_,hl,hr,_,_,_,_⟩ := off_thin_native_single_alias_raw_fields N d 0 0 0 1 G base z hZ hRet
  exact off_thin_empty_native_word_ne N d 0 0 G z hZ
    ((List.length_eq_zero_iff.mp hl).trans (List.length_eq_zero_iff.mp hr).symm)

def offThinEmptyAnchor (e : Edge) (side : Bool) : ℕ := if side then e.1 else e.2

def offThinEmptyStart (e : Edge) (side : Bool) : ℕ := if side then e.2 else e.1

theorem off_thin_empty_port_edge (e : Edge) (he : e.1≤e.2) (side : Bool) :
    edge (offThinEmptyAnchor e side) (offThinEmptyStart e side)=e := by
  cases e with
  | mk u v => cases side <;> simp [offThinEmptyAnchor,offThinEmptyStart,edge_comm v u,edge_of_le he]

theorem off_thin_empty_graph_anchor (G : Graph) (e : Edge) (he : e∈G.toFinset)
    (side : Bool) : offThinEmptyAnchor e side∈graphEndpoints G := by
  cases side
  · exact (graphRight G ⟨e,he⟩).property
  · exact (graphLeft G ⟨e,he⟩).property

def offThinEmptyPhysicalPort (G : Graph) (e : Edge) (he : e∈G.toFinset)
    (hSort : ∀ f∈G.toFinset,f.1<f.2) (side : Bool) : OffThinPhysicalPort G := by
  let x : GraphVertex G := ⟨offThinEmptyAnchor e side,off_thin_empty_graph_anchor G e he side⟩
  have hNe : offThinEmptyStart e side≠x.val := by
    have H := hSort e he
    cases side <;> simp [x,offThinEmptyStart,offThinEmptyAnchor,H.ne,H.ne']
  let s := (offFreshSpokeNeighborEquiv G x hSort).symm
    ⟨offThinEmptyStart e side,hNe,(off_thin_empty_port_edge e (hSort e he).le side).symm ▸ he⟩
  exact ⟨x,s,s⟩

theorem off_thin_empty_physical_port_labels (G : Graph) (e : Edge) (he : e∈G.toFinset)
    (hSort : ∀ f∈G.toFinset,f.1<f.2) (side : Bool) :
    let A := offThinEmptyPhysicalPort G e he hSort side
    A.x.val=offThinEmptyAnchor e side ∧
      offThinSpokeLabel G A.x hSort A.s=offThinEmptyStart e side ∧ A.s=A.t := by
  unfold offThinEmptyPhysicalPort offThinSpokeLabel
  simp

def offThinEmptyPortRims (G : Graph) (e : Edge) (he : e∈G.toFinset)
    (hSort : ∀ f∈G.toFinset,f.1<f.2) (side : Bool) (m : ℕ) : Finset (List ℕ) :=
  let A := offThinEmptyPhysicalPort G e he hSort side
  offThinPhysicalRimListRoster G A.x hSort m A.s A.t {e.1,e.2}

def offThinEmptyRimTipSet (N : ℕ) (G : Graph) (e : Edge) (side : Bool)
    (a : ℕ) (R : List ℕ) (old : Bool) : Finset Offer :=
  let s := offThinEmptyStart e side
  let P := {e.1,e.2}∪R.dropLast.toFinset
  let f := edge (offThinEmptyAnchor e side) (((s::R)[a]?).getD s)
  (offFreshIncidentOffers (liveProposals (physicalCompleteOffers N) G) f.1 f.2).filter
    (fun τ=>decide (degreeGateThird (canonicalEdge f.1 f.2) τ∈P)=old)

abbrev OffThinEmptyEnvelopes (N : ℕ) (G : Graph) (e : Edge) (he : e∈G.toFinset)
    (hSort : ∀ f∈G.toFinset,f.1<f.2) (a b : ℕ) (old : Bool) :=
  Σ side : Bool, Σ R : ↥(offThinEmptyPortRims G e he hSort side (a+b)),
    ↥(offThinEmptyRimTipSet N G e side a R.val old)

/-- A ticket records the root endpoint choice, its independent
physical closed tape, and the exact offer. The splice conditions
are tested on the two actual replay words at their given lengths. -/
def OffThinEmptyTicketRepresents
    {N : ℕ} {G : Graph} {e : Edge} {he : e∈G.toFinset}
    {hSort : ∀ f∈G.toFinset,f.1<f.2} {a b : ℕ} {old : Bool}
    (q : OffThinEmptyEnvelopes N G e he hSort a b old) (z : DegreeGateHostMarkedObject) : Prop :=
  let x := offThinEmptyAnchor e q.1
  let s := offThinEmptyStart e q.1
  let T := liveProposals (physicalCompleteOffers N) G
  ∃ (L V : List ℕ) (y : ℕ) (W W' : DegreeGateWord),
    L.length=a ∧ V.length=b ∧ (s::L).getLast?=some y ∧ (s::V).getLast?=some y ∧
    s::q.2.1.val=(s::L).dropLast++(s::V).reverse ∧
    OffShortAliasRimTrace x s L W ∧ OffShortAliasRimTrace x s V W' ∧
    degreeGateAllowedWord T e none W ∧ degreeGateAllowedWord T e none W' ∧ W≠W' ∧
    (∀ i, DegreeGateSharedIndex W W' i↔i<0) ∧
    (offNativePairFootprint e W W').card+1=2+a+b ∧
    ((e,(W,W'),q.2.2.val)∈if old then offThinActualCompleteOldTipRow T e W W'
        (edge x y).1 (edge x y).2 else offShortActualCompleteFreshTipRow T e W W'
        (edge x y).1 (edge x y).2) ∧
    z=(e,(W,W'),q.2.2.val)

abbrev OffThinEmptyTickets (N : ℕ) (G : Graph) (e : Edge) (he : e∈G.toFinset)
    (hSort : ∀ f∈G.toFinset,f.1<f.2) (a b : ℕ) (old : Bool) :=
  {q : OffThinEmptyEnvelopes N G e he hSort a b old // ∃ z,OffThinEmptyTicketRepresents q z}

theorem off_thin_empty_physical_ticket_admit
    (N d a b : ℕ) (G : Graph) (e : Edge) (base : Offer) (old : Bool)
    (hSort : ∀ f∈G.toFinset,f.1<f.2) (he : e∈G.toFinset)
    (hN : e∈(physicalCompleteGraph N).toFinset.filter (fun f=>f∈G)) (hd : a+b<d)
    (q : OffThinEmptyEnvelopes N G e he hSort a b old)
    (z : DegreeGateHostMarkedObject) (hz : OffThinEmptyTicketRepresents q z) :
    z∈offThinEmptyCell N d a b G base old ∧ z.1=e := by
  rcases q with ⟨side,R,τ⟩
  let x := offThinEmptyAnchor e side
  let s := offThinEmptyStart e side
  let T := liveProposals (physicalCompleteOffers N) G
  obtain ⟨L,V,y,W,W',hL,hV,hYL,hYR,_,hTraceL,hTraceR,hAllowL,hAllowR,
    hNe,hCut,hOne,hTip,rfl⟩ := hz
  change (s::L).getLast?=some y at hYL
  change (s::V).getLast?=some y at hYR
  have hBase : edge x s=e := off_thin_empty_port_edge e (hSort e he).le side
  have hWL : W.length=a := (off_short_alias_rim_trace_length _ _ _ _ hTraceL).symm.trans hL
  have hWR : W'.length=b := (off_short_alias_rim_trace_length _ _ _ _ hTraceR).symm.trans hV
  have hEL : degreeGateWordEnd e W=edge x y := by
    simpa only [hBase,hYL,Option.getD_some] using off_thin_rim_word_end x s L W hTraceL
  have hER : degreeGateWordEnd e W'=edge x y := by
    simpa only [hBase,hYR,Option.getD_some] using off_thin_rim_word_end x s V W' hTraceR
  have hCanon : canonicalEdge (edge x y).1 (edge x y).2=edge x y := by
    have H : (edge x y).1≤(edge x y).2 := min_le_max
    exact Prod.ext (min_eq_left H) (max_eq_right H)
  refine ⟨(off_thin_empty_cell_mem N d a b G base old _).mpr ?_,rfl⟩
  cases old
  · exact off_thin_actual_complete_fresh_row_admit N d a b 0 (a+b+1) G base e W W'
      (edge x y).1 (edge x y).2 hN hWL hWR (by omega) (by omega) (Nat.zero_le _) (Nat.zero_le _)
      (by omega) hNe hCut hAllowL hAllowR (hEL.trans hCanon.symm) (hER.trans hCanon.symm)
      (by simpa using hOne) _ hTip
  · exact off_thin_actual_complete_old_row_admit N d a b 0 (a+b+1) G base e W W'
      (edge x y).1 (edge x y).2 hN hWL hWR (by omega) (by omega) hNe hCut hAllowL hAllowR
      (hEL.trans hCanon.symm) (hER.trans hCanon.symm) (by simpa using hOne) _ hTip

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
