module

public import TrueFourCycleAnnotatedRelabelStop
@[expose] public section

/-! Physical open-cone geometry and the exact measured finite indexed
clock law now use the same stopping event. The only extension to the
integer address display is a deterministic dummy fill, never a
product sample on irrelevant addresses. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open AnnotatedProgram
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

namespace AnnotatedProgram

variable {Q Q' Q'' V E A : Type*}

theorem relabel_compose (f : Q→Q') (g : Q'→Q'') (P : AnnotatedProgram Q V E A) :
    (P.relabel f).relabel g=P.relabel (g∘f) := by
  induction P with
  | stop a => rfl
  | emit e p ih => simp only [relabel,ih]
  | ask q e next ih => simp only [relabel,Function.comp_apply,ih]

theorem relabel_bind {B : Type*} (f : Q→Q') (P : AnnotatedProgram Q V E A)
    (next : A→AnnotatedProgram Q V E B) :
    (P.bind next).relabel f=(P.relabel f).bind (fun a=>(next a).relabel f) := by
  induction P with
  | stop a => rfl
  | emit e p ih => simp only [relabel,bind,ih]
  | ask q e cont ih => simp only [relabel,bind,ih]

end AnnotatedProgram

variable {O C Rep : Type*} {g : Graph} {os : List Offer}

private theorem finite_history_same_label_projection (P : Presentation O C g os) (core : Finset Offer)
    (kind : O→OfferType os) (owner : O→HostEdge g) (hKind : ∀ o,(kind o).val=P.kind o)
    (D : ℕ) (Js : List (OwnedTimedJob O C Rep)) :
    (finiteTimedHistory P core kind owner D Js).relabel finiteClockEmbed =
      ownedTimedHistory P core (fun a=>(owner a).val) D Js := by
  induction Js with
  | nil => rfl
  | cons J Js ih =>
    simp only [finiteTimedHistory,ownedTimedHistory,relabel_bind,finiteTimedJob,ownedTimedJob,
      relabel_compose,ih]
    congr 1
    have hF : (finiteClockEmbed ∘ fun o => finiteOwnedKey core (kind o) (owner o) (J.slot o)) =
        fun o=>coreOwnedClockKey core (P.kind o) (owner o).val (J.slot o) := by
      funext o
      rw [Function.comp_apply,finiteClockEmbed_apply,hKind]
    rw [hF]

def fillClockEmbedding {Q Q' : Type*} (emb : Q↪Q') (x : Q→ℝ) : Q'→ℝ := by
  classical
  exact fun a => if h : ∃ q,emb q=a then x (Classical.choose h) else 0

theorem fillClockEmbedding_comp {Q Q' : Type*} (emb : Q↪Q') (x : Q→ℝ) :
    fillClockEmbedding emb x ∘ emb=x := by
  funext q
  unfold Function.comp fillClockEmbedding
  have hh : ∃ u,emb u=emb q := ⟨q,rfl⟩
  rw [dite_eq_left hh,emb.injective (Classical.choose_spec hh)]

set_option maxHeartbeats 2000000 in
theorem finite_owned_open_cone_first_alias_support [DecidableEq Rep]
    (P : Presentation O C g os) (hHost : ∀ T∈os,faceEdges T⊆g.toFinset)
    (D : ℕ) (Js : List (OwnedTimedJob O C Rep))
    {L n : ℕ} (v : ℕ) (vs : Fin (L+1) ↪ ℕ) (hv : ∀ i,v≠vs i) (hL : 3≤L)
    (hLive : conePathCore v vs⊆g.toFinset)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hBound : ∀ e∈g.toFinset,e.2<n)
    (hRoots : ∀ J∈Js,(P.data J.root).focus⊆conePathCore v vs)
    (original : Finset Edge) (hOrg : conePathSeed v vs⊆original)
    (offers : Finset Offer) (hOffer : ∀ T∈os,T∈offers)
    (hEnabled : ∀ T∈offers,enabled original T=true)
    (kind : O→OfferType os) (owner : O→HostEdge g) (hKind : ∀ o,(kind o).val=P.kind o)
    (hOwner : ∀ c o,o∈P.catalog c →
      (owner o).val∈(P.data c).focus ∧ (owner o).val∈faceEdges (P.kind o))
    (x : FiniteOwnedKey g os Rep→ℝ)
    (r q : FiniteOwnedKey g os Rep) (d e : Action C O) :
    let core := offers.filter (fun T => decide (∃ j : Fin L,faceVerts T={v,vs j.castSucc,vs j.succ}))
    let P₀ := finiteTimedHistory P core kind owner D Js
    let stopped := (P₀.stopWithMarkers finitePhysicalKey (fun _ => none)).run x
    let seed := conePathCore v vs
    let seen := extraSupport seed
    stopped.2=.inr ((r,d),(q,e)) →
    (∃ f ∈ within seen g.toFinset, f∉seed ∧ (insert f seed).card=3+2*(L-1)+2) ∨
      ∃ (b : ℕ) (code : CappedShapeCode n seed.card b 0 1 21)
        (G : LabelledPlane PhysicalShapeNode) (M X : Finset Edge),
        M.card≤21 ∧ decodeCappedShape seed seen code=some (G,M,X) ∧
        X.card=3+2*(L-1+(b+1))+2 ∧ X⊆g.toFinset := by
  classical
  intro core P₀ stopped seed seen h
  let emb : FiniteOwnedKey g os Rep↪PhysicalOwnedKey Rep :=
    ⟨finiteClockEmbed,finiteClockEmbed_injective⟩
  let kEmb : FinitePhysicalKey os Rep↪Offer×Rep :=
    ⟨fun z => (z.1.val,z.2),fun z w h => Prod.ext
      (Subtype.ext (congrArg (fun w : Offer×Rep=>w.1) h)) (congrArg (fun w : Offer×Rep=>w.2) h)⟩
  let largeGet := fillClockEmbedding emb x
  have hBig := empty_stopWithMarkers_relabel_run emb kEmb finitePhysicalKey physicalClockKey
    (fun _ => rfl) P₀ largeGet
  rw [show largeGet∘emb=x from fillClockEmbedding_comp emb x] at hBig
  rw [show P₀.relabel emb = ownedTimedHistory P core (fun a=>(owner a).val) D Js from
    finite_history_same_label_projection P core kind owner hKind D Js] at hBig
  change _ = (stopped.1,mapAliasAnswer emb stopped.2) at hBig
  have hb := congrArg Prod.snd hBig
  rw [h] at hb
  exact actual_owned_open_cone_first_alias_support P hHost D Js v vs hv hL hLive hCanon
    hBound hRoots original hOrg offers hOffer hEnabled (fun a=>(owner a).val) hOwner
    largeGet (emb r) (emb q) d e hb

end
end JSP960.TrueFourCycle

