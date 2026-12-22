module

public import CriticalQueryTrueResidualSimplePathsLogBudget
public import TerminalDegreeNativePathLaw
@[expose] public section
namespace JSP960.TerminalDegreeAdaptive.ManySpines
open Finset CriticalQuery CriticalQuery.Predictable CriticalQuery.Reference
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookSingleSurvival Catalog Visits PriorCompetition SeedAndAncestors
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {g : Graph} {os : List Offer} {L : ℕ}
local instance : DecidableEq (Address (Fin 3) g os L) := Classical.decEq _

abbrev P3DriverEvent (g : Graph) (os : List Offer) (L R : ℕ) :=
  Fin (R+1)×Event (Address (Fin 3) g os L)

abbrev P3DriverKey (g : Graph) (os : List Offer) (L R : ℕ) :=
  OfferType os⊕(Fin (R+1)×Address (Fin 3) g os L)

abbrev P3DriverRecord (g : Graph) (os : List Offer) (L R m : ℕ) :=
  DegreePacked (P3DriverEvent g os L R) (Fin (m+1)) Bool (P3DriverKey g os L R)

def p3DriverKey {R : ℕ} (o : P3DriverEvent g os L R) : P3DriverKey g os L R :=
  degreePhysicalToken o.1 o.2

def p3DriverIndex (R k : ℕ) : Fin (R+1) := ⟨min k R,by omega⟩

def p3DriverRecordWords {R m : ℕ} (v : P3DriverRecord g os L R m) :
    List (OfferType os) :=
  (words (v.1.back.map (fun a=>a.1.2))).map (fun a=>a.2)

def p3DriverHistoryKeys {A : Type*} {R m : ℕ}
    (h : List (A×P3DriverRecord g os L R m)) : Finset (P3DriverKey g os L R) := by
  classical
  exact (h.flatMap (fun q=>q.2.1.back.map (fun a=>p3DriverKey a.1))).toFinset

def p3DriverHistoryLabels {A : Type*} {R m : ℕ}
    (h : List (A×P3DriverRecord g os L R m)) : Finset ℕ :=
  degreeOldLabels (h.flatMap (fun q=>(p3DriverRecordWords q.2).map Subtype.val))

def P3DriverGoodHistory {A : Type*} {R m : ℕ} (cap : ℕ)
    (h : List (A×P3DriverRecord g os L R m)) : Prop :=
  (∀ q∈h,(p3DriverRecordWords q.2).length≤cap) ∧
    ∀ q∈h,∀ a∈q.2.1.back,a.1.1.val<h.length

theorem p3_driver_history_label_cap {A : Type*} {R m : ℕ} (cap : ℕ)
    (h : List (A×P3DriverRecord g os L R m))
    (hg : P3DriverGoodHistory cap h) (hR : h.length≤R) :
    (p3DriverHistoryLabels h).card≤3*R*cap := by
  unfold p3DriverHistoryLabels
  refine (degree_old_labels_card _).trans ?_
  have h' := degree_read_batches_count (h.map (fun q=>(p3DriverRecordWords q.2).map Subtype.val)) cap (by
    intro row hr
    obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hr
    simpa only [List.length_map] using hg.1 q hq)
  rw [←List.flatMap_def,List.length_map] at h'
  exact (Nat.mul_le_mul_left _ (h'.trans (Nat.mul_le_mul_right _ hR))).trans_eq (by ring)

theorem p3_driver_fresh_checkpoints {A : Type*} {R m : ℕ} (cap : ℕ)
    (h : List (A×P3DriverRecord g os L R m))
    (hg : P3DriverGoodHistory cap h) (hR : h.length≤R) (o : Address (Fin 3) g os L) :
    Sum.inr (p3DriverIndex R h.length,o)∉p3DriverHistoryKeys h := by
  classical
  intro hh
  obtain ⟨q,hq,hp⟩:=List.mem_flatMap.mp (List.mem_toFinset.mp hh)
  obtain ⟨x,hx,hEq⟩:=List.mem_map.mp hp
  have ht := hg.2 q hq x hx
  obtain ⟨⟨j,e⟩,y⟩:=x
  cases e with
  | read p => cases hEq
  | enter p =>
    have he := congrArg (fun w : Fin (R+1)×Address (Fin 3) g os L=>w.1.val) (Sum.inr.inj hEq)
    change j.val<h.length at ht
    change j.val=min h.length R at he
    rw [min_eq_left hR] at he
    omega

theorem p3_driver_seen_face {A : Type*} {R m : ℕ}
    (h : List (A×P3DriverRecord g os L R m)) (T : OfferType os)
    (hT : Sum.inl T∈p3DriverHistoryKeys h) :
    faceVerts T.val⊆p3DriverHistoryLabels h := by
  classical
  obtain ⟨q,hq,hp⟩:=List.mem_flatMap.mp (List.mem_toFinset.mp hT)
  obtain ⟨a,ha,hEq⟩:=List.mem_map.mp hp
  obtain ⟨⟨i,o⟩,y⟩:=a
  cases o with
  | enter a => cases hEq
  | read a =>
    have hA : a.2=T := Sum.inl.inj hEq
    apply degree_old_labels_contains_eager_type
    apply List.mem_flatMap.mpr
    refine ⟨q,hq,List.mem_map.mpr ⟨T,?_,rfl⟩⟩
    apply List.mem_map.mpr
    exact ⟨a,RegisteredSupport.words_of_read (List.mem_map.mpr ⟨_,ha,rfl⟩),hA⟩

theorem p3_driver_history_labels_bounded {A : Type*} {R m n : ℕ}
    (hRange : ∀ T∈os,∀ v∈faceVerts T,v<n)
    (h : List (A×P3DriverRecord g os L R m)) :
    ∀ v∈p3DriverHistoryLabels h,v<n := by
  classical
  intro v hv
  obtain ⟨T,hT,hV⟩:=mem_biUnion.mp hv
  obtain ⟨q,hq,hm⟩:=List.mem_flatMap.mp (List.mem_toFinset.mp hT)
  obtain ⟨t,ht,rfl⟩:=List.mem_map.mp hm
  exact hRange _ (List.mem_toFinset.mp t.2) _ hV

theorem p3_driver_key_history_map {A : Type*} {R m : ℕ}
    (h obs : List (A×P3DriverRecord g os L R m)) :
    degreeReadTrialKeys (fun _ _ v=>degreeObservedRecordKeys p3DriverKey (degreeDropLogBound v)) h obs =
      p3DriverHistoryKeys obs.reverse := by
  classical
  ext k
  induction obs generalizing h with
  | nil => simp [degreeReadTrialKeys,p3DriverHistoryKeys]
  | cons q qs ih =>
    have hI := ih ((q.1,q.2)::h)
    simp only [p3DriverHistoryKeys,List.mem_toFinset,degreeObservedRecordKeys,degreeDropLogBound] at hI
    simp only [degreeReadTrialKeys,mem_union,List.reverse_cons,p3DriverHistoryKeys,
      List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.mem_toFinset,
      List.mem_append,degreeObservedRecordKeys,degreeDropLogBound]
    rw [hI]
    exact or_comm

def p3DriverProgram {A : Type*}
    {R m : ℕ} (live : A→Prop) [DecidablePred live]
    (c : A→List (Call (Fin 3) g os L)) (fuel : ℕ)
    (h : List (A×P3DriverRecord g os L R m)) (a : A) :
    Program (P3DriverEvent g os L R) (Fin (m+1)) Bool :=
  if live a then degreeAdaptProgram (p3DriverIndex R h.length) Fin.castSucc
    (p3PriorityPlan fuel (Fin.last (m+1)) (c a)) else .stop false

def p3DriverRun {A : Type*}
    {R m : ℕ} (live : A→Prop) [DecidablePred live]
    (c : A→List (Call (Fin 3) g os L)) (fuel J : ℕ)
    (h : List (A×P3DriverRecord g os L R m)) (a : A)
    (z : P3DriverKey g os L R→Fin (m+1)) : P3DriverRecord g os L R m :=
  degreePackedRecord p3DriverKey p3DriverKey (degreeTaggedCap J) z
    (p3DriverProgram live c fuel h a) (p3DriverHistoryKeys h)

theorem p3_driver_appends_valid {A : Type*} {R m : ℕ}
    (hw : ∀ a∈os.toFinset,Eligible g a) (live : A→Prop) [DecidablePred live]
    (c : A→List (Call (Fin 3) g os L)) (fuel J M : ℕ)
    (hc : ∀ a,live a→(∀ r∈c a,Regular (physicalCall r)) ∧
      (∀ r∈c a,fuel+r.history.back.length≤L+1) ∧ (c a).Pairwise (fun r s=>r.root≠s.root) ∧ (c a).length≤3)
    (hM : ∀ e : HostEdge g,((physicalCatalog g os.toFinset hw).offers e).card≤M)
    (h : List (A×P3DriverRecord g os L R m)) (a : A)
    (z : P3DriverKey g os L R→Fin (m+1))
    (hg : P3DriverGoodHistory ((J+3)*(2*M)) h) :
    P3DriverGoodHistory ((J+3)*(2*M)) ((a,p3DriverRun live c fuel J h a z)::h) := by
  classical
  let r := p3DriverRun live c fuel J h a z
  have hTag : ∀ o∈r.1.back,o.1.1=p3DriverIndex R h.length := by
    intro o ho
    by_cases hL : live a
    · exact degree_adapted_read_tag _ _ _ _ _ _ _ _ _ o
        (by simpa only [r,p3DriverRun,degreePackedRecord,p3DriverProgram,ite_eq_left hL] using ho)
    · simp only [r,p3DriverRun,degreePackedRecord,p3DriverProgram,ite_eq_right hL,
        degreeLogEval,List.not_mem_nil] at ho
  have hCount : (p3DriverRecordWords r).length≤(J+3)*(2*M) := by
    by_cases hL : live a
    · let j := p3DriverIndex R h.length
      have he := degree_adapted_logged_record j Fin.castSucc
        (p3DriverKey (os:=os) (g:=g) (L:=L) (R:=R)) p3DriverKey z (degreeTaggedCap J)
        (degreePhysicalCapReject J) (degree_tagged_cap_natural J _ j) (p3DriverHistoryKeys h) []
        (p3PriorityPlan fuel (Fin.last (m+1)) (c a))
      have hB := p3_logged_real_reads_count hw j (c a) (hc a hL).1 fuel J M (hc a hL).2.1 (hc a hL).2.2.1
        (Fin.last (m+1)) id (fun o=>Fin.castSucc (z (p3DriverKey (j,o)))) (p3DriverHistoryKeys h) hM
      have he' := congrArg (fun q=>q.1.map Prod.fst) he
      simp only [degreeStripTaggedRecord,List.map_map,Function.comp_def,List.map_nil] at he'
      unfold p3DriverRecordWords
      rw [List.length_map]
      rw [show r.1.back.map (fun a=>a.1.2)=_ from (by
        simpa only [r,p3DriverRun,degreePackedRecord,p3DriverProgram,ite_eq_left hL] using he')]
      exact hB.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_left (hc a hL).2.2.2 _))
    · simp [r,p3DriverRun,degreePackedRecord,p3DriverProgram,hL,p3DriverRecordWords,degreeLogEval,words]
  constructor
  · intro q hq
    rcases List.mem_cons.mp hq with rfl|hq
    · exact hCount
    · exact hg.1 q hq
  · intro q hq o ho
    rcases List.mem_cons.mp hq with rfl|hq
    · rw [hTag o ho]
      simp [p3DriverIndex]
    · have hh := hg.2 q hq o ho
      simp only [List.length_cons]
      omega

#print axioms p3_driver_appends_valid
end
end JSP960.TerminalDegreeAdaptive.ManySpines

