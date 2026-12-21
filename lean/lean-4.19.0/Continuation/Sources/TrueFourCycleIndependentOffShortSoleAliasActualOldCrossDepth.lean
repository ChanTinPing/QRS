module

public import TrueFourCycleIndependentOffShortSoleAliasActualOldSelectedPack
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- The exact portions of a selected object's readback needed for
same-(q,j) reconstruction. No ambient prefix or original root is
part of the local key. -/
structure OffShortOldLocalReadback (N a b : ℕ) (G : Graph) (shared : Bool) where
  x : ℕ
  s : ℕ
  t : ℕ
  y : ℕ
  L : List ℕ
  R : List ℕ
  aLen : L.length=a
  rLen : R.length=b
  positive : 0<a+b
  left : DegreeGateWord
  right : DegreeGateWord
  traceL : OffShortAliasRimTrace x s L left
  traceR : OffShortAliasRimTrace x t R right
  endL : (s::L).getLast?=some y
  endR : (t::R).getLast?=some y
  σ : Offer
  f : CutEdge G
  fOn : f.val∈faceEdges σ
  q : Fin ((1+a+b)+1)→Fin N
  qBank : q∈offShortAliasFixedLiveWheelBank N (1+a+b) shared
  qLive : offShortAliasFixedSeed N (1+a+b) shared q⊆G.toFinset
  line : if shared then
      ∃ w,List.ofFn (fun i=>(q i).val)=x::w::(offShortAliasJoinedRim (s::L) (t::R)).dropLast ∧
        faceEdges σ={edge x s,edge x w,edge s w} ∧ s=t
    else List.ofFn (fun i=>(q i).val)=x::offShortAliasJoinedRim (s::L) (t::R) ∧
        faceEdges σ={edge x s,edge x t,edge s t} ∧ s≠t

def OffShortOldLocalReadback.pivot {N a b : ℕ} {G : Graph} {shared : Bool}
    (c : OffShortOldLocalReadback N a b G shared) : Fin 3 :=
  offShortAliasSigmaPivotCode c.σ c.f.val c.fOn

def OffShortOldLocalReadback.leftWord {N a b : ℕ} {G : Graph} {shared : Bool}
    (c : OffShortOldLocalReadback N a b G shared) : DegreeGateWord :=
  (c.σ,edge c.x c.s)::c.left

def OffShortOldLocalReadback.rightWord {N a b : ℕ} {G : Graph} {shared : Bool}
    (c : OffShortOldLocalReadback N a b G shared) : DegreeGateWord :=
  (c.σ,edge c.x c.t)::c.right

private theorem off_short_old_same_faceEdges_offer (σ τ : Offer)
    (h : faceEdges σ=faceEdges τ) : σ=τ := by
  have hAB : edge σ.a σ.b∈faceEdges σ := by simp [faceEdges,Offer.edges,edge,min_eq_left σ.ab.le,max_eq_right σ.ab.le]
  have hBC : edge σ.b σ.c∈faceEdges σ := by simp [faceEdges,Offer.edges,edge,min_eq_left σ.bc.le,max_eq_right σ.bc.le]
  have hNe : edge σ.a σ.b≠edge σ.b σ.c := by
    intro he
    rcases edge_eq_iff.mp he with he|he
    · exact σ.ab.ne he.1
    · exact (σ.ab.trans σ.bc).ne he.1
  exact offer_eq_of_two_edges hNe hAB hBC (h ▸ hAB) (h ▸ hBC)

/-- Once the two actual ordered merged rims have been recovered,
the same pivot code recovers the real prefix endpoint. Both local
words are literally equal, not just equinumerous. -/
theorem off_short_old_actual_cross_depth_from_line
    {N a b : ℕ} {G : Graph} {shared : Bool}
    (c c' : OffShortOldLocalReadback N a b G shared)
    (hj : c.pivot=c'.pivot)
    (hx : c.x=c'.x) (hs : c.s=c'.s) (ht : c.t=c'.t)
    (hσ : c.σ=c'.σ)
    (hJoin : offShortAliasJoinedRim (c.s::c.L) (c.t::c.R)=
      offShortAliasJoinedRim (c'.s::c'.L) (c'.t::c'.R)) :
    c.f=c'.f ∧ c.x=c'.x ∧ c.y=c'.y ∧ c.leftWord=c'.leftWord ∧ c.rightWord=c'.rightWord := by
  have hLeft := c.aLen.trans c'.aLen.symm
  have hJoin' : offShortAliasJoinedRim (c.s::c.L) (c.t::c.R)=
      offShortAliasJoinedRim (c.s::c'.L) (c.t::c'.R) := by simpa only [hs,ht] using hJoin
  have hLastL : (c.s::c'.L).getLast?=some c'.y := by rw [hs]; exact c'.endL
  have hLastR : (c.t::c'.R).reverse.head?=some c'.y := by
    rw [ht]
    simpa only [List.head?_reverse] using c'.endR
  have hLastR₀ : (c.t::c.R).reverse.head?=some c.y := by
    simpa only [List.head?_reverse] using c.endR
  have hMeet := off_short_actual_old_decode_meeting c.s c.t c.L c.R c'.L c'.R c.y c'.y
    hLeft c.endL hLastL hJoin'
  have hRW : OffShortAliasRimTrace c.x c.s c'.L c'.left := by rw [hx,hs]; exact c'.traceL
  have hRV : OffShortAliasRimTrace c.x c.t c'.R c'.right := by rw [hx,ht]; exact c'.traceR
  have hWords := off_short_old_local_suffixes_of_joined c.x c.s c.t c.y c'.y
    c.L c.R c'.L c'.R c.left c.right c'.left c'.right c.σ hLeft
    c.endL hLastL hLastR₀ hLastR hJoin' c.traceL c.traceR hRW hRV
  have hF : c.f=c'.f := by
    apply Subtype.ext
    unfold OffShortOldLocalReadback.pivot at hj
    have hOn : c'.f.val∈faceEdges c.σ := hσ.symm ▸ c'.fOn
    have hSig : offShortAliasSigmaPivotCode c'.σ c'.f.val c'.fOn =
        offShortAliasSigmaPivotCode c.σ c'.f.val hOn := by
      congr 1
      exact hσ.symm
    rw [hSig] at hj
    exact off_short_alias_sigma_pivot_injective c.σ c.f.val c'.f.val c.fOn hOn hj
  exact ⟨hF,hx,hMeet,by simpa [OffShortOldLocalReadback.leftWord,hσ,hx,hs] using congrArg Prod.fst hWords,
    by simpa [OffShortOldLocalReadback.rightWord,hσ,hx,ht] using congrArg Prod.snd hWords⟩

private theorem off_short_old_decline_closed_last (J : List ℕ) (s : ℕ)
    (h : J.getLast?=some s) : J.dropLast++[s]=J := by
  induction J using List.reverseRecOn with
  | nil => simp at h
  | append_singleton A t ih =>
    have ht : t=s := by simpa using h
    subst t
    simp

private theorem off_short_old_dropLast_head
    (A : List ℕ) (s : ℕ) (h : 0<A.length) :
    (s::A).dropLast.head?=some s := by
  cases A with
  | nil => simp at h
  | cons a A => simp

/-- The actual wheel code, together with the actual Fin 3 pivot
tag, determines the entire common decoded data across different
original roots and across different retained depths. -/
theorem off_short_old_actual_cross_depth_key
    {N a b : ℕ} {G : Graph} {shared : Bool}
    (c c' : OffShortOldLocalReadback N a b G shared)
    (hq : c.q=c'.q) (hj : c.pivot=c'.pivot) :
    c.f=c'.f ∧ c.x=c'.x ∧ c.y=c'.y ∧ c.leftWord=c'.leftWord ∧ c.rightWord=c'.rightWord := by
  let J := offShortAliasJoinedRim (c.s::c.L) (c.t::c.R)
  let J' := offShortAliasJoinedRim (c'.s::c'.L) (c'.t::c'.R)
  obtain ⟨K,hK,hLast,hLen⟩ := off_short_old_joined_ends c.s c.t c.y c.L c.R c.endL c.endR
  obtain ⟨K',hK',hLast',hLen'⟩ := off_short_old_joined_ends c'.s c'.t c'.y c'.L c'.R c'.endL c'.endR
  have hQ := congrArg (fun A : Fin ((1+a+b)+1)→Fin N=>List.ofFn (fun i=>(A i).val)) hq
  dsimp only at hQ
  cases shared with
  | false =>
    have h := c.line
    have h' := c'.line
    change List.ofFn (fun i=>(c.q i).val)=c.x::J ∧ _ at h
    change List.ofFn (fun i=>(c'.q i).val)=c'.x::J' ∧ _ at h'
    rw [h.1,h'.1] at hQ
    obtain ⟨hx,hJ⟩ := List.cons.inj hQ
    have hJJ : c.s::K=c'.s::K' := hK.symm.trans (hJ.trans hK')
    have hs : c.s=c'.s := (List.cons.inj hJJ).1
    have ht : c.t=c'.t := Option.some.inj (hLast.symm.trans ((congrArg List.getLast? hJJ).trans hLast'))
    have hσ := off_short_old_same_faceEdges_offer c.σ c'.σ (by rw [h.2.1,h'.2.1,hx,hs,ht])
    exact off_short_old_actual_cross_depth_from_line c c' hj hx hs ht hσ hJ
  | true =>
    obtain ⟨w,hw,hFace,hSt⟩ := c.line
    obtain ⟨w',hw',hFace',hSt'⟩ := c'.line
    change List.ofFn (fun i=>(c.q i).val)=c.x::w::J.dropLast at hw
    change List.ofFn (fun i=>(c'.q i).val)=c'.x::w'::J'.dropLast at hw'
    rw [hw,hw'] at hQ
    obtain ⟨hx,hRest⟩ := List.cons.inj hQ
    obtain ⟨hW,hDrop⟩ := List.cons.inj hRest
    have hKK : (c.s::K).dropLast=(c'.s::K').dropLast := by
      rw [←hK,←hK']; exact hDrop
    have hPos : 0<K.length := by rw [hLen,c.aLen,c.rLen]; exact c.positive
    have hPos' : 0<K'.length := by rw [hLen',c'.aLen,c'.rLen]; exact c'.positive
    have hs : c.s=c'.s := Option.some.inj
      ((off_short_old_dropLast_head K c.s hPos).symm.trans
        ((congrArg List.head? hKK).trans (off_short_old_dropLast_head K' c'.s hPos')))
    have ht : c.t=c'.t := hSt.symm.trans (hs.trans hSt')
    have hJ : J=J' := by
      have hl : J.getLast?=some c.t := by unfold J; rw [hK]; exact hLast
      have hr : J'.getLast?=some c'.t := by unfold J'; rw [hK']; exact hLast'
      rw [←off_short_old_decline_closed_last J c.t hl,
        ←off_short_old_decline_closed_last J' c'.t hr,hDrop,ht]
    have hσ := off_short_old_same_faceEdges_offer c.σ c'.σ (by rw [hFace,hFace',hx,hs,hW])
    exact off_short_old_actual_cross_depth_from_line c c' hj hx hs ht hσ hJ

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
