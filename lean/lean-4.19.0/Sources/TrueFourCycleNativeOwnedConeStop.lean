module

public import TrueFourCycleAnnotatedHonesty
@[expose] public section

/-! The reverse owned-clock replay on a fixed open cone now produces a
physical support certificate at an actual stopping event: both markers
come from the literal chronology, not from support existence after an
independent completed alternative tape. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline PhysicalInvocation
open AnnotatedProgram
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

variable {O C Rep : Type*} {g : Graph} {os : List Offer}

structure OwnedTimedJob (O C Rep : Type*) where
  root : C
  horizon : ℝ
  slot : O→Rep

abbrev PhysicalOwnedKey (Rep : Type*) := (Offer×Option Edge)×Rep

def ownedTimedJob (P : Presentation O C g os) (core : Finset Offer) (owner : O→Edge)
    (D : ℕ) (J : OwnedTimedJob O C Rep) :
    AnnotatedProgram (PhysicalOwnedKey Rep) ℝ (Action C O) Bool :=
  (annotatedTimed P.catalog P.next D J.root J.horizon).relabel
    (fun o => coreOwnedClockKey core (P.kind o) (owner o) (J.slot o))

def ownedTimedHistory (P : Presentation O C g os) (core : Finset Offer) (owner : O→Edge)
    (D : ℕ) :
    List (OwnedTimedJob O C Rep)→AnnotatedProgram (PhysicalOwnedKey Rep) ℝ (Action C O) Unit
  | [] => .stop ()
  | J::Js => (ownedTimedJob P core owner D J).bind (fun _ => ownedTimedHistory P core owner D Js)

def projectedOwnedJob (P : Presentation O C g os) (core : Finset Offer) (owner : O→Edge)
    (x : PhysicalOwnedKey Rep→ℝ) (J : OwnedTimedJob O C Rep) : MixedJob O C ℝ :=
  ⟨fun o => x (coreOwnedClockKey core (P.kind o) (owner o) (J.slot o)),J.root,J.horizon⟩

theorem ownedTimedHistory_true_chronology (P : Presentation O C g os) (core : Finset Offer)
    (owner : O→Edge) (D : ℕ) (Js : List (OwnedTimedJob O C Rep))
    (x : PhysicalOwnedKey Rep→ℝ) :
    ((ownedTimedHistory P core owner D Js).run x).1 =
      mixedTrace P D (Js.map (projectedOwnedJob P core owner x)) := by
  induction Js with
  | nil => rfl
  | cons J Js ih =>
    simp only [ownedTimedHistory,AnnotatedProgram.run_bind,ownedTimedJob,relabel_runs,
      annotatedTimed_runs,List.map_cons,mixedTrace,mixedJobTrace,projectedOwnedJob,Function.comp_def,ih]

def isOwnedCatalogRead (P : Presentation O C g os) (core : Finset Offer) (owner : O→Edge)
    (key : PhysicalOwnedKey Rep) (a : Action C O) : Prop :=
  ∃ c o, o∈P.catalog c ∧ a=.read c o ∧ ∃ r, key=coreOwnedClockKey core (P.kind o) (owner o) r

theorem ownedTimedHistory_allAsks (P : Presentation O C g os) (core : Finset Offer)
    (owner : O→Edge) (D : ℕ) (Js : List (OwnedTimedJob O C Rep)) :
    AllAsks (isOwnedCatalogRead P core owner) (ownedTimedHistory P core owner D Js) := by
  induction Js with
  | nil => trivial
  | cons J Js ih =>
    have h := (annotatedTimed_all_catalogReads P.catalog P.next D J.root J.horizon).relabel
      (fun o => coreOwnedClockKey core (P.kind o) (owner o) (J.slot o))
      (ok':=isOwnedCatalogRead P core owner)
      (fun o a ⟨c,hc,ha⟩ => ⟨c,o,hc,ha,J.slot o,rfl⟩)
    exact h.bind (fun _ => ih)

set_option maxHeartbeats 2000000 in
theorem actual_owned_open_cone_first_alias_support [DecidableEq Rep]
    (P : Presentation O C g os) (hHost : ∀ T∈os,faceEdges T⊆g.toFinset)
    (D : ℕ) (Js : List (OwnedTimedJob O C Rep))
    {L n : ℕ} (v : ℕ) (vs : Fin (L+1) ↪ ℕ) (hv : ∀ i,v≠vs i) (hL : 3≤L)
    (hLive : conePathCore v vs⊆g.toFinset)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hBound : ∀ e∈g.toFinset,e.2<n)
    (hRoots : ∀ J∈Js,(P.data J.root).focus⊆conePathCore v vs)
    (original : Finset Edge) (hOrg : conePathSeed v vs⊆original)
    (offers : Finset Offer) (hOffer : ∀ T∈os,T∈offers)
    (hEnabled : ∀ T∈offers,enabled original T=true)
    (owner : O→Edge) (hOwner : ∀ c o,o∈P.catalog c →
      owner o∈(P.data c).focus ∧ owner o∈faceEdges (P.kind o))
    (x : PhysicalOwnedKey Rep→ℝ)
    (r q : PhysicalOwnedKey Rep) (d e : Action C O) :
    let core := offers.filter (fun T => decide (∃ j : Fin L,faceVerts T={v,vs j.castSucc,vs j.succ}))
    let P₀ := ownedTimedHistory P core owner D Js
    let stopped := (P₀.stopWithMarkers physicalClockKey (fun _ => none)).run x
    let seed := conePathCore v vs
    let seen := extraSupport seed
    stopped.2=.inr ((r,d),(q,e)) →
    (∃ f ∈ within seen g.toFinset, f∉seed ∧ (insert f seed).card=3+2*(L-1)+2) ∨
      ∃ (b : ℕ) (code : CappedShapeCode n seed.card b 0 1 21)
        (G : LabelledPlane PhysicalShapeNode) (M X : Finset Edge),
        M.card≤21 ∧ decodeCappedShape seed seen code=some (G,M,X) ∧
        X.card=3+2*(L-1+(b+1))+2 ∧ X⊆g.toFinset := by
  intro core P₀ stopped seed seen h
  classical
  have hNext := stopped_marker_alias_next physicalClockKey x (fun _=>none) P₀ r q d e h
  have hOld := first_marker_alias_is_old physicalClockKey x P₀ r q d e h
  have hHon := stopped_alias_markers_honest physicalClockKey x (fun _=>none) P₀
    (ownedTimedHistory_allAsks P core owner D Js) (by simp) r q d e h
  obtain ⟨⟨c,o,ho,rfl,s,rfl⟩,⟨c',o',ho',rfl,s',rfl⟩⟩ := hHon
  have hId : P.kind o=P.kind o' ∧ s=s' := by
    simpa only [coreOwnedClockKey,physicalClockKey,Prod.mk.injEq] using hOld.1
  obtain ⟨hSame,rfl⟩ := hId
  have hPrivate : ¬∃ j : Fin L,faceVerts (P.kind o')={v,vs j.castSucc,vs j.succ} := by
    intro hJ
    have hoK : P.kind o'∈core :=
      Finset.mem_filter.mpr ⟨hOffer _ (P.sound c' o' ho').1,decide_eq_true hJ⟩
    exact hOld.2.1 (by simp [coreOwnedClockKey,hSame,hoK])
  have hEF : owner o≠owner o' := by
    intro he
    exact hOld.2.1 (by simp [coreOwnedClockKey,hSame,he])
  have hh (J : MixedJob O C ℝ) (hJ : J∈Js.map (projectedOwnedJob P core owner x)) :
      (P.data J.root).focus⊆seed := by
    obtain ⟨A,hA,rfl⟩ := List.mem_map.mp hJ
    exact hRoots A hA
  have hNP : stopped.1++[Action.read c' o'] <+: mixedTrace P D (Js.map (projectedOwnedJob P core owner x)) :=
    by rw [←ownedTimedHistory_true_chronology P core owner D Js x]; exact hNext
  exact preplanted_open_cone_alias_gives_support_code P hHost D
    (Js.map (projectedOwnedJob P core owner x)) v vs hv hL hLive hCanon hBound hh
    original hOrg offers hOffer hEnabled hNP hOld.2.2
    (hOwner c o ho).1 (hOwner c' o' ho').1 (hOwner c o ho).2 (hOwner c' o' ho').2 hEF hSame hPrivate

end
end JSP960.TrueFourCycle

