module

public import TrueFourCycleCoreOwnedClockKeys
public import TrueFourCyclePreplantedActualStop
@[expose] public section

/-! A genuine attempted alias in a preplanted effective cone cannot
be the first geometric event merely because it was an eager read.
The potential new query exposes no vertex. Its two focus edges
already force the extra unless it is a named core type or the same
private physical owner. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline PhysicalInvocation
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

variable {O C : Type*} {g : Graph} {os : List Offer}

theorem preplanted_outside_orientation
    (P : Presentation O C g os)
    (hHost : ∀ T∈os,faceEdges T⊆g.toFinset)
    {seed : Finset Edge} {seen : Finset ℕ} {xs : List (Action C O)} {roots : Set C}
    (h : Chronology P seen xs) (hc : Causal P.next (roots,∅) xs)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hSeed : seed⊆within seen g.toFinset)
    (hKinds : ∀ T∈os,enabled seed T=true ∨ faceEdges T⊆seed)
    (hRoots : ∀ c∈roots,(P.data c).focus⊆seed)
    (offers : Finset Offer) (hOffer : ∀ T∈os,T∈offers) :
    let L := h.birthLog P hHost hCanon hSeed
    let K := L.asResourceForest.retain (L.repairMarks offers)
    (∀ c o, Action.read c o∈xs → outsideCanonical P L K c) ∧
      (∀ c o, Action.invoke c o∈xs → outsideCanonical P L K c) := by
  intro L K
  apply hc.good_callers
  · refine ⟨fun c hC e he _ hNot _ => (hNot (hRoots c hC he)).elim,?_⟩
    simp
  · intro c o hInv hPrev
    obtain ⟨hCat,hVerts⟩ := h.invoked_face_known P hInv
    have hM := (P.sound c o hCat).1
    rcases hKinds _ hM with hEn|hPre
    · have he : L.enrolled = advance P seen xs := h.birthLog_enrolled P hHost hCanon hSeed
      have hAd : L.asEnrollment.admitted (P.kind o) :=
        ⟨L.known_face_registered _ (hHost _ hM) (he.symm ▸ hVerts),hEn⟩
      exact outsideCanonical_step P L offers K (BirthLog.marks_in_retained_core L offers)
        (L.asResourceForest.retain_closed (L.repairMarks offers)) hCat (hOffer _ hM) hAd hPrev
    · intro e he _ hNot _
      rw [P.childFocus c o hCat] at he
      exact (hNot (hPre (Finset.mem_sdiff.mp he).1)).elim

theorem preplanted_enabled_or_inside
    (_P : Presentation O C g os) (seed : Finset Edge) (seen : Finset ℕ)
    (hHost : ∀ T∈os,faceEdges T⊆g.toFinset)
    (hAll : within seen g.toFinset = seed) :
    ∀ T∈os,enabled seed T = true ∨ faceEdges T⊆seed := by
  intro T hT
  by_cases hE : enabled seed T=true
  · exact Or.inl hE
  · apply Or.inr
    unfold enabled at hE
    simp only [decide_eq_true_eq] at hE
    obtain ⟨x,hx,y,hy,hDiff⟩ := Finset.one_lt_card.mp
      (show 1<(faceEdges T∩seed).card by omega)
    have hxe := (Finset.mem_inter.mp hx).1
    have hye := (Finset.mem_inter.mp hy).1
    have hxR : x∈within seen g.toFinset := hAll.symm ▸ (Finset.mem_inter.mp hx).2
    have hyR : y∈within seen g.toFinset := hAll.symm ▸ (Finset.mem_inter.mp hy).2
    have hV := two_focus_resources_enroll_face hxe hye hDiff
      (Finset.mem_filter.mp hxR).2.1 (Finset.mem_filter.mp hxR).2.2
      (Finset.mem_filter.mp hyR).2.1 (Finset.mem_filter.mp hyR).2.2
    intro u hu
    rw [←hAll]
    have hEnds := face_edge_endpoints hu
    exact Finset.mem_filter.mpr ⟨hHost _ hT hu,hV hEnds.1,hV hEnds.2⟩

set_option maxHeartbeats 1500000 in
theorem preplanted_private_distinct_reads_force_extra
    (P : Presentation O C g os)
    (hHost : ∀ T∈os,faceEdges T⊆g.toFinset)
    {seed : Finset Edge} {seen : Finset ℕ} {xs : List (Action C O)} {roots : Set C}
    (h : Chronology P seen xs) (hc : Causal P.next (roots,∅) xs)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hAll : within seen g.toFinset=seed)
    (hRoots : ∀ c∈roots,(P.data c).focus⊆seed)
    (offers core : Finset Offer) (hOffer : ∀ T∈os,T∈offers)
    (hCore : ∀ T∈os,faceEdges T⊆seed → T∈core)
    {c d : C} {o p : O} (ho : Action.read c o∈xs) (hp : Action.read d p∈xs)
    {e f : Edge} (he : e∈(P.data c).focus) (hf : f∈(P.data d).focus)
    (heF : e∈faceEdges (P.kind o)) (hfF : f∈faceEdges (P.kind p))
    (hDiff : e≠f) (hSame : P.kind o=P.kind p) (hOutside : P.kind p∉core) :
    0<(extraSnapshot P seed seen xs).card := by
  classical
  have hSeed : seed⊆within seen g.toFinset := hAll.symm ▸ Finset.Subset.rfl
  let L := h.birthLog P hHost hCanon hSeed
  have hE : extraSnapshot P seed seen xs=L.extra := h.extraSnapshot_eq P hHost hCanon hSeed
  by_contra! hNo
  have hEmpty : L.extra=∅ := Finset.card_eq_zero.mp (by rw [←hE]; omega)
  let K := L.asResourceForest.retain (L.repairMarks offers)
  have hMarkEmpty : L.repairMarks offers=∅ := Finset.card_eq_zero.mp (by
    have hs : ∀ U,(within U L.seed).card≤L.seed.card*U.card := by
      intro U
      by_cases hU : U=∅
      · simp [hU,within]
      · exact (Finset.card_filter_le _ _).trans
          (Nat.le_mul_of_pos_right _ (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hU)))
    have hR := L.repairMarks_card offers L.seed.card hs
    rw [hEmpty,Finset.card_empty,mul_zero] at hR
    omega)
  have hK : K=∅ := by
    simp [K,ResourceForest.retain,hMarkEmpty]
  have hKind := preplanted_enabled_or_inside P seed seen hHost hAll
  have hOr := preplanted_outside_orientation P hHost h hc hCanon hSeed hKind hRoots offers hOffer
  have hRead₁ := h.read_focus_known_at_end P ho
  have hRead₂ := h.read_focus_known_at_end P hp
  have hT := (P.sound d p hRead₂.1).1
  have hEn : enabled seed (P.kind p)=true :=
    (hKind _ hT).resolve_right (fun hb => hOutside (hCore _ hT hb))
  have hV := two_focus_resources_enroll_face (hSame ▸ heF) hfF hDiff
    (hRead₁.2 e he).1 (hRead₁.2 e he).2 (hRead₂.2 f hf).1 (hRead₂.2 f hf).2
  have hEnrolled : L.enrolled = advance P seen xs := h.birthLog_enrolled P hHost hCanon hSeed
  have hAd : L.asEnrollment.admitted (P.kind p) :=
    ⟨L.known_face_registered _ (hHost _ hT) (hEnrolled.symm ▸ hV),hEn⟩
  have hBirth : L.asEnrollment.birthFace (P.kind p) := by
    by_contra hh
    obtain ⟨u,_,hu⟩ := exceptional_has_extra hAd hh
    change u∈L.extra at hu
    simp [hEmpty] at hu
  obtain ⟨i,hi⟩ := L.birthFace_index hBirth
  have hOld (q : C) (r : O) (hq : Action.read q r∈xs) (s : Edge)
      (hs : s∈(P.data q).focus) (hsF : s∈faceEdges (P.kind r))
      (hT : P.kind r=P.kind p) : s=pivotResource L i := by
    have hSpec := (h.read_focus_known_at_end P hq).1
    rw [hT,L.birthFace_edges i hi] at hsF
    simp only [Finset.mem_insert,Finset.mem_singleton] at hsF
    have forbidden (b : Bool) (hh : s=L.bornEdge i b) : False := by
      obtain ⟨U,hU,hOwn⟩ := hOr.1 q r hq s hs (hh ▸ L.bornEdge_ordinary i b)
        (hh ▸ L.bornEdge_not_seed i b) (by rw [show
          L.asResourceForest.retain (L.repairMarks offers)=∅ from hK]; simp)
      have hEq := L.ownsType_unique hOwn ⟨i,b,hh,hi⟩
      exact ((P.sound q r hSpec).2.1) (hT.trans hEq.symm ▸ hU.symm)
    rcases hsF with hh|hh|hh
    · exact hh
    · exact (forbidden false hh).elim
    · exact (forbidden true hh).elim
  exact hDiff ((hOld c o ho e he heF hSame).trans (hOld d p hp f hf hfF rfl).symm)

/-- The final attempted eager clock read is not counted as a new
physical enrollment. Thus the extra was already present strictly
before the first conflicting read, not supplied by that read. -/
theorem preplanted_attempted_alias_already_has_extra
    (P : Presentation O C g os)
    (hHost : ∀ T∈os,faceEdges T⊆g.toFinset)
    {seed : Finset Edge} {seen : Finset ℕ} {pref : List (Action C O)} {roots : Set C}
    {c d : C} {o p : O}
    (h : Chronology P seen (pref++[Action.read d p]))
    (hc : Causal P.next (roots,∅) (pref++[Action.read d p]))
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hAll : within seen g.toFinset=seed)
    (hRoots : ∀ q∈roots,(P.data q).focus⊆seed)
    (offers core : Finset Offer) (hOffer : ∀ T∈os,T∈offers)
    (hCore : ∀ T∈os,faceEdges T⊆seed → T∈core)
    (ho : Action.read c o∈pref)
    {e f : Edge} (he : e∈(P.data c).focus) (hf : f∈(P.data d).focus)
    (heF : e∈faceEdges (P.kind o)) (hfF : f∈faceEdges (P.kind p))
    (hDiff : e≠f) (hSame : P.kind o=P.kind p) (hOutside : P.kind p∉core) :
    0<(extraSnapshot P seed seen pref).card := by
  rw [←extraSnapshot_read P seed seen pref d p]
  exact preplanted_private_distinct_reads_force_extra P hHost h hc hCanon hAll hRoots offers core
    hOffer hCore (List.mem_append_left _ ho) (List.mem_append_right _ (by simp))
    he hf heF hfF hDiff hSame hOutside

end
end JSP960.TrueFourCycle


