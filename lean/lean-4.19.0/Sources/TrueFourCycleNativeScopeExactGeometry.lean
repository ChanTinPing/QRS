module

public import TrueFourCycleNativeScopeGeometryBeforeAlias
@[expose] public section

/-! Exact law of the *geometry-only* stopped real/substituted
scanners. Under the cleaned coordinate choice the auxiliary
clock-alias stop can be removed completely, with the literal
attempted geometry marker retained. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.FirstRead
open AnnotatedProgram MeasureTheory JSP960.BookPrivateCavity
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Q K V E A : Type*}

theorem AnnotatedProgram.marker_completion_is_exact [DecidableEq Q] [DecidableEq K]
    (kind : Q→K) (get : Q→V) (s : SeenMarkers Q K E)
    (P : AnnotatedProgram Q V E A) (a : A)
    (h : ((P.stopWithMarkers kind s).run get).2=.inl a) :
    P.run get=(((P.stopWithMarkers kind s).run get).1,a) := by
  induction P generalizing s with
  | stop _ =>
    simp only [stopWithMarkers,run,Sum.inl.injEq] at h ⊢
    exact congrArg (fun b=>([],b)) h
  | emit e p ih =>
    simp only [stopWithMarkers,run] at h ⊢
    rw [ih s h]
  | ask q e p ih =>
    cases hS : s (kind q) with
    | none =>
      simp only [stopWithMarkers,hS,run] at h ⊢
      rw [ih (get q) _ h]
    | some b =>
      obtain ⟨r,d⟩ := b
      by_cases hi : r=q
      · simp only [stopWithMarkers,hS,hi,ite_true,run] at h ⊢
        rw [ih (get q) s h]
      · simp [stopWithMarkers,hS,hi,run] at h

variable {Root Rep : Type*} {g : Graph} {os : List Offer} {B : ℕ}
local instance (ban : Finset Offer) : DecidableEq (ScopeKeys g os B ban Rep) := Classical.decEq _
local instance : DecidableEq (RealKeys os Rep) := Classical.decEq _

set_option maxHeartbeats 3500000 in
theorem actual_scoped_geometry_stop_exact_signed
    [Fintype Root] [Fintype Rep]
    (hinit : ∀ T∈os,Eligible g T)
    (seed : Finset Edge) (seen : Finset ℕ) (ban : Finset Offer) (D : ℕ)
    (Js : List (PhysicalTimedStage (Call Root g os B) Rep))
    (hLen : 0<B)
    (hRoot : ∀ J∈Js,(physicalCall J.root).focus⊆seed)
    (hWord : ∀ J∈Js,J.root.history.back=[] ∧ J.root.parent=none)
    (hCap : ∀ J∈Js,D+J.root.history.back.length≤B)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hAll : within seen g.toFinset=seed)
    (hBan : ∀ T∈os,T∈ban↔faceEdges T⊆seed)
    (score : List (Action (Call Root g os B) (Address Root g os B))×
      (Unit⊕Action (Call Root g os B) (Address Root g os B))→ℝ) :
    let Q := ScopeKeys g os B ban Rep
    let K := RealKeys os Rep
    let P := actualPresentation Root g os B hinit
    let U := scopedTimedHistory seed ban D Js
    let good := fun xs=>extraSnapshot P seed seen xs=∅
    let G := U.stopAtMarkerGuard (sequenceGuard good) []
    (∫ x : Tape Q K ℝ,score (G.run (fun q=>x (.inr (scopedReplayClockPhysical ban q))))
      ∂PriorityClockLaw.clockMeasure clockMeasure) =
      ∫ x : Tape Q K ℝ,score (G.run (fun q=>x (.inl q))) ∂PriorityClockLaw.clockMeasure clockMeasure := by
  classical
  intro Q K P U good G
  let S := G.stopWithMarkers (scopedReplayClockPhysical ban) (fun _=>none)
  have hEqual (x : Q→ℝ) : S.run x=((G.run x).1,.inl (G.run x).2) := by
    cases h : (S.run x).2 with
    | inl a =>
      have hG := G.marker_completion_is_exact (scopedReplayClockPhysical ban) x (fun _=>none) a h
      apply Prod.ext
      · exact (congrArg Prod.fst hG).symm
      · exact h.trans (congrArg Sum.inl (congrArg Prod.snd hG).symm)
    | inr v =>
      obtain ⟨⟨p,d⟩,⟨q,e⟩⟩ := v
      exact (actual_scoped_owner_cannot_stop_before_geometry hinit seed seen ban D Js hLen
        hRoot hWord hCap hCanon hAll hBan x p q d e h).elim
  let extended (z : List (Action (Call Root g os B) (Address Root g os B))×
      ((Unit⊕Action (Call Root g os B) (Address Root g os B))⊕
        ((Q×Action (Call Root g os B) (Address Root g os B))×
          (Q×Action (Call Root g os B) (Address Root g os B))))) : ℝ :=
    match z.2 with
    | .inl a => score (z.1,a)
    | .inr _ => 0
  have hR := scopedTimedHistory_geometry_signed_transport seed ban D Js (sequenceGuard good) extended
  change (∫ x : Tape Q K ℝ,extended (S.run (fun q=>x (.inr (scopedReplayClockPhysical ban q))))
      ∂PriorityClockLaw.clockMeasure clockMeasure) =
      ∫ x : Tape Q K ℝ,extended (S.run (fun q=>x (.inl q))) ∂PriorityClockLaw.clockMeasure clockMeasure at hR
  simpa only [hEqual,extended] using hR

end
end JSP960.TrueFourCycle

