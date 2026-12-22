module

public import TrueFourCycleNativeSignedGeometric
public import TrueFourCycleNativeCleanStopProof
@[expose] public section

/-! The geometric and type stops are transparent on the literal
clean six-world history. In particular the same root signs are
read out on it, without assuming independent read coordinates
along that history. -/
namespace JSP960.TrueFourCycle.AnnotatedProgram
open JSP960.BookSingleSurvival JSP960.BookJointSurvival.FirstRead
open scoped List
variable {Q V E A : Type*}

theorem marker_guard_query_prefix
    (guard : List E→E→Bool) (get : Q→V) (pref : List E) (P : AnnotatedProgram Q V E A) :
    ((P.stopAtMarkerGuard guard pref).queryProgram.run get).1 <+: (P.queryProgram.run get).1 := by
  induction P generalizing pref with
  | stop _ => exact List.prefix_rfl
  | emit e p ih =>
    cases h : guard pref e
    · simpa only [stopAtMarkerGuard,h,Bool.false_eq_true,ite_false,queryProgram] using ih (pref++[e])
    · simp [stopAtMarkerGuard,h,queryProgram,Program.run]
  | ask q e p ih =>
    cases h : guard pref e
    · simp only [stopAtMarkerGuard,h,Bool.false_eq_true,ite_false,queryProgram,Program.run]
      exact (List.prefix_cons_inj q).mpr (ih (get q) (pref++[e]))
    · simp [stopAtMarkerGuard,h,queryProgram,Program.run]

theorem actual_marker_for_every_queried_coordinate
    (ok : Q→E→Prop) (P : AnnotatedProgram Q V E A) (h : AllAsks ok P) (get : Q→V) :
    ∀ q∈(P.queryProgram.run get).1,∃ w∈(P.run get).1,ok q w := by
  induction P with
  | stop a => simp [queryProgram,Program.run]
  | emit e p ih =>
    intro q hq
    obtain ⟨w,hw,hW⟩ := ih h q hq
    exact ⟨w,List.mem_cons_of_mem _ hw,hW⟩
  | ask q e p ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · exact ⟨e,List.mem_cons_self,h.1⟩
    · obtain ⟨w,hw,hW⟩ := ih (get q) (h.2 (get q)) a ha
      exact ⟨w,List.mem_cons_of_mem _ hw,hW⟩

end JSP960.TrueFourCycle.AnnotatedProgram

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.FirstRead
open AnnotatedProgram
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {O C Rep : Type*} {g : Graph} {os : List Offer}

def finiteOwnedReadHonesty (P : Presentation O C g os) (core : Finset Offer)
    (kind : O→OfferType os) (owner : O→HostEdge g)
    (key : FiniteOwnedKey g os Rep) (w : Action C O) : Prop :=
  ∃ c o, o∈P.catalog c ∧ w=.read c o ∧ ∃ r,key=finiteOwnedKey core (kind o) (owner o) r

theorem finiteTimedHistoryBits_all_asks_honest
    (P : Presentation O C g os) (core : Finset Offer)
    (kind : O→OfferType os) (owner : O→HostEdge g) (D : ℕ) (Js : List (OwnedTimedJob O C Rep)) :
    AllAsks (finiteOwnedReadHonesty P core kind owner) (finiteTimedHistoryBits P core kind owner D Js) := by
  induction Js with
  | nil => trivial
  | cons J Js ih =>
    have h := (annotatedTimed_all_catalogReads P.catalog P.next D J.root J.horizon).relabel
      (fun o=>finiteOwnedKey core (kind o) (owner o) (J.slot o))
      (ok':=finiteOwnedReadHonesty P core kind owner)
      (fun o w ⟨c,hc,hw⟩=>⟨c,o,hc,hw,J.slot o,rfl⟩)
    exact h.bind (fun _=>ih.bind (fun _=>True.intro))

set_option maxHeartbeats 1400000 in
theorem actual_clean_geometry_type_stops_keep_signed_bits
    (P : Presentation O C g os)
    (core : Finset Offer) (kind : O→OfferType os) (hKind : ∀ o,(kind o).val=P.kind o)
    (owner : O→HostEdge g)
    (hOwner : ∀ c o,o∈P.catalog c → (owner o).val∈(P.data c).focus ∧ (owner o).val∈faceEdges (P.kind o))
    (D : ℕ) (Js : List (OwnedTimedJob O C Rep))
    (seed : Finset Edge) (seen : Finset ℕ) (roots : Set C)
    (hHost : ∀ T∈os,faceEdges T⊆g.toFinset)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hAll : within seen g.toFinset=seed)
    (hRoots : ∀ c∈roots,(P.data c).focus⊆seed)
    (hCore : ∀ T∈os,faceEdges T⊆seed → T∈core)
    (get : FiniteOwnedKey g os Rep→ℝ)
    (hCh : Chronology P seen ((finiteTimedHistoryBits P core kind owner D Js).run get).1)
    (hCa : Causal P.next (roots,∅) ((finiteTimedHistoryBits P core kind owner D Js).run get).1)
    (hClean : extraSnapshot P seed seen ((finiteTimedHistoryBits P core kind owner D Js).run get).1=∅) :
    let U := finiteTimedHistoryBits P core kind owner D Js
    let S := (U.stopAtMarkerGuard (actualMarkedGeometryGuard P seed seen 1) []).stopWithGroupOwner
      Prod.fst Prod.fst (fun _=>none)
    S.run get=((U.run get).1,.inl (.inl (U.run get).2)) := by
  classical
  intro U S
  let guard := actualMarkedGeometryGuard P seed seen 1
  let guarded := U.stopAtMarkerGuard guard []
  have hGuard (pre : List (Action C O)) (e : Action C O) (hp : pre++[e]<+:(U.run get).1) :
      guard ([]++pre) e=false := by
    obtain ⟨rest,hFull⟩ := hp
    have hC : Chronology P seen ((pre++[e])++rest) := hFull.symm ▸ hCh
    have hSeed : seed⊆within seen g.toFinset := hAll ▸ Finset.Subset.refl _
    have hSub := extraSnapshot_monotone_append P hHost hC hCanon hSeed
    have hEmpty : extraSnapshot P seed seen (pre++[e])=∅ := by
      apply Finset.subset_empty.mp
      rw [hFull,hClean] at hSub
      exact hSub
    simp [guard,actualMarkedGeometryGuard,hEmpty]
  have hGuarded : guarded.run get=((U.run get).1,.inl (U.run get).2) :=
    marker_guard_completes_on_safe_trace guard get [] U hGuard
  have hWords : (guarded.queryProgram.run get).1<+:(U.queryProgram.run get).1 :=
    marker_guard_query_prefix guard get [] U
  have hAllAsks := finiteTimedHistoryBits_all_asks_honest P core kind owner D Js
  have hGroup : groupNoConflict Prod.fst Prod.fst (guarded.queryProgram.run get).1 := by
    intro a ha b hb hSame
    obtain ⟨w,hw,c,o,ho,rfl,rs,rfl⟩ := actual_marker_for_every_queried_coordinate
      (finiteOwnedReadHonesty P core kind owner) U hAllAsks get a (hWords.subset ha)
    obtain ⟨z,hz,d,f,hf,rfl,ss,rfl⟩ := actual_marker_for_every_queried_coordinate
      (finiteOwnedReadHonesty P core kind owner) U hAllAsks get b (hWords.subset hb)
    change kind o=kind f at hSame
    have hTy : P.kind o=P.kind f := by rw [←hKind o,←hKind f,hSame]
    by_cases hK : (kind f).val∈core
    · simp [finiteOwnedKey,hSame,hK]
    · have hEF : (owner o).val=(owner f).val := by
        apply Classical.byContradiction
        intro hDifferent
        have hx : 0<(extraSnapshot P seed seen (U.run get).1).card :=
          preplanted_private_distinct_reads_force_extra P hHost hCh hCa hCanon hAll
            hRoots os.toFinset core (fun T hT=>List.mem_toFinset.mpr hT) hCore hw hz
            (hOwner c o ho).1 (hOwner d f hf).1 (hOwner c o ho).2 (hOwner d f hf).2 hDifferent hTy
            (by simpa only [hKind] using hK)
        have hZ : extraSnapshot P seed seen (U.run get).1=∅ := hClean
        rw [hZ] at hx
        simp at hx
      have he : owner o=owner f := Subtype.ext hEF
      simp [finiteOwnedKey,hSame,he]
  have hRun := group_owner_completes_on_compatible_trace Prod.fst Prod.fst get (fun _=>none)
    guarded (by simp [groupCompatible]) hGroup
  change (guarded.stopWithGroupOwner Prod.fst Prod.fst (fun _=>none)).run get=_
  rw [hRun,hGuarded]

end
end JSP960.TrueFourCycle

