module

public import CriticalQueryTrueResidualSimplePathsScanner
@[expose] public section

/-! On a clean completed private scan, a historical read is either
a historical seed or has an actually entered witness ending at a
historical label. Even the eager location of the conflicting read
need not have been entered. -/
namespace JSP960.TerminalDegreeAdaptive.ManySpines
open Finset JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookJointSurvival
open JSP960.BookSingleSurvival Catalog Visits PriorCompetition ScaffoldClosure SeedAndAncestors PathLayout
open CanonicalDefect Chronological SeedOrigin ActualSpines LongBin RegisteredSupport VisitUnique DefectPaths
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {R : Type*} {g : Graph} {os : List Offer} {L : ℕ}

theorem p3_plan_clean_entry_born
    (hi : ∀ T∈os,Eligible g T) (plan : List (Call R g os L×ℝ))
    (c : Call R g os L) (fuel : ℕ) (t : ℝ) (hc : (c,t)∈plan)
    (get : Address R g os L→ℝ)
    (legal : ∀ e∈(trialsTrace plan fuel get),Legal e.address)
    (S : Snapshot (spec hi (fun c=>∃ t,(c,t)∈plan)) (lift (trialsTrace plan fuel get) legal).reverse)
    (o : Address R g os L) (ho : Event.enter o∈(canonicalVisits c fuel t get).1) :
    ∃ (z : ℕ) (hz : 0<S.state.data.rank z),
      (S.owners.birth z hz).occ.1=o ∧ BornOver o z := by
  classical
  let tr := trialsTrace plan fuel get
  have hsubset : ∀ e∈(canonicalVisits c fuel t get).1,e∈tr := fun e he=>List.mem_flatMap.mpr ⟨(c,t),hc,he⟩
  have he : Event.enter o∈(lift tr legal).map erase := by simpa only [erase_lift] using hsubset _ ho
  obtain ⟨w,hw,he⟩:=List.mem_map.mp he
  cases w with
  | read a => cases he
  | enter a =>
    have hao : a.1=o := Event.enter.inj he
    have hr0 := (canonical_entry_has_prior_read c fuel t get o ho).subset
      (by simp : Event.read o∈[Event.read o,Event.enter o])
    have hr : Event.read o∈(lift tr legal).map erase := by simpa only [erase_lift] using hsubset _ hr0
    obtain ⟨w,hw',heq⟩:=List.mem_map.mp hr
    cases w with
    | enter b => cases heq
    | read b =>
      have hbo : b.1=o := Event.read.inj heq
      have hba : b=a := Subtype.ext (hbo.trans hao.symm)
      subst b
      obtain ⟨z,hz,hOwner,hBorn⟩:=chronological_bornOver hi (fun c=>∃ t,(c,t)∈plan) S a
        (List.mem_reverse.mpr hw) (words_of_read (List.mem_reverse.mpr hw'))
      exact ⟨z,hz,(congrArg Subtype.val hOwner).trans hao,hao ▸ hBorn⟩

theorem p3_clean_old_read_true_path
    (hi : ∀ T∈os,Eligible g T) (plan : List (Call R g os L×ℝ))
    (c : Call R g os L) (fuel cap : ℕ) (t : ℝ) (hc : (c,t)∈plan)
    (get : Address R g os L→ℝ)
    (legal : ∀ e∈(trialsTrace plan fuel get),Legal e.address)
    (S : Snapshot (spec hi (fun c=>∃ t,(c,t)∈plan)) (lift (trialsTrace plan fuel get) legal).reverse)
    (hN : (canonicalVisits c fuel t get).1.Nodup)
    (hCap : (canonicalVisits c fuel t get).1.countP degreeEntryBit≤cap)
    (hr : Regular (physicalCall c)) (U H : Finset ℕ) (hU : ∀ x∈U,S.state.data.rank x=0)
    (hRoot : DegreeFocusAway c H)
    (o : Address R g os L) (ho : Event.read o∈(canonicalVisits c fuel t get).1)
    (hOld : faceVerts o.2.val⊆H) :
    ∃ (w : ℕ) (p : List (OfferType os)) (born : Address R g os L→ℕ),
      w∈H ∧ w∉U ∧ p.length≤cap ∧ p.length≤fuel ∧ 0<p.length ∧
      pathConditions get fuel c t p ∧
      (∀ q∈ancestryAddresses c p,BornOver q (born q)) ∧
      degreeFreshAlong U ((ancestryAddresses c p).map born) ∧
      ((ancestryAddresses c p).map born).getLast?=some w := by
  classical
  let tr := (canonicalVisits c fuel t get).1
  have hEntry : ∃ q,Event.enter q∈tr ∧ ¬∃ z∉H,BornOver q z := by
    by_contra! hNo
    exact degree_canonical_read_avoids_old_face hi H c fuel t get hr hRoot hNo o ho hOld
  obtain ⟨q,hq,hBad⟩:=hEntry
  obtain ⟨p,hP0,hP,hLast,hSub,hPath⟩:=actual_path_with_competitor_losses c fuel t get q hq
  let A := ancestryAddresses c p
  have hAll (a : {a // a∈A}) : ∃ z, ∃ hz : 0<S.state.data.rank z,
      (S.owners.birth z hz).occ.1=a.val ∧ BornOver a.val z := by
    have hh : Event.enter a.val∈ancestryEntries c p := by
      rw [ancestry_append_entry]
      exact List.mem_map.mpr ⟨_,a.2,rfl⟩
    exact p3_plan_clean_entry_born hi plan c fuel t hc get legal S _ (hSub.subset hh)
  choose z hz hB hPhi using hAll
  let born (a : Address R g os L) := if h : a∈A then z ⟨a,h⟩ else 0
  have hZ (a) (ha : a∈A) : born a=z ⟨a,ha⟩ := dif_pos ha
  have hBorn (a) (ha : a∈A) : BornOver a (born a) := hZ a ha ▸ hPhi ⟨a,ha⟩
  have hPos (a) (ha : a∈A) : 0<S.state.data.rank (born a) := hZ a ha ▸ hz ⟨a,ha⟩
  have hInj : Set.InjOn born {a | a∈A} := by
    intro a ha b hb he
    change a∈A at ha
    change b∈A at hb
    rw [hZ a ha,hZ b hb] at he
    have hO (a : {a // a∈A}) :
        (if h : 0<S.state.data.rank (z a) then some (S.owners.birth (z a) h).occ.1 else none)=some a.val := by
      rw [dif_pos (hz a),hB a]
    have h := congrArg (fun v : ℕ=>if h : 0<S.state.data.rank v then
      some (S.owners.birth v h).occ.1 else none) he
    dsimp only at h
    rw [hO ⟨a,ha⟩,hO ⟨b,hb⟩] at h
    exact Option.some.inj h
  have hNA : A.Nodup := by
    have hM := hSub.nodup hN
    rw [ancestry_append_entry] at hM
    exact List.Nodup.of_map Event.enter hM
  have hFresh : degreeFreshAlong U (A.map born) := by
    apply degree_fresh_from_nodup U _ (List.Nodup.map_on (fun a ha b hb h=>hInj ha hb h) hNA)
    intro v hv hV
    obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hv
    exact (Nat.ne_of_gt (hPos a ha)) (hU _ hV)
  have hQa : q∈A := List.mem_of_getLast? hLast
  have hOldQ : born q∈H := Classical.byContradiction (fun hn=>hBad ⟨born q,hn,hBorn q hQa⟩)
  have hCapP : p.length≤cap := by
    have h := List.Sublist.countP_le (p:=degreeEntryBit) hSub
    rw [ancestry_append_entry,List.countP_map] at h
    have hR : (fun x=>degreeEntryBit (Event.enter x)) = fun _ : Address R g os L=>true := rfl
    rw [show degreeEntryBit ∘ Event.enter = (fun _ : Address R g os L=>true) from hR,
      List.countP_true,ancestry_length] at h
    exact h.trans hCap
  refine ⟨born q,p,born,hOldQ,(fun hh=>(Nat.ne_of_gt (hPos q hQa)) (hU _ hh)),hCapP,hP,
    List.length_pos_iff.mpr hP0,hPath,hBorn,hFresh,?_⟩
  simp [A,List.getLast?_map,hLast]

#print axioms p3_clean_old_read_true_path
end
end JSP960.TerminalDegreeAdaptive.ManySpines

