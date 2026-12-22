module

public import TrueFourCycleNativePrivateDeepOrigin
public import TrueFourCycleNativeCanonicalLogicalRaw
@[expose] public section

/-! The finite old replay clock relation is exact. Its raw keys are
the real triangle type and priority replica. Its logical keys keep
a single named factor clock, or the initial attachment and its exact
private address. Every untouched port keeps *all* of its private
coordinates, at every retained finite depth, unused by this prefix. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root I J Rep : Type*} {g : Graph} {os : List Offer} {B : ℕ}

abbrev ScopedReplayClock (g : Graph) (os : List Offer) (B : ℕ) (ban : Finset Offer) (Rep : Type*) :=
  (OfferType os ⊕ (HostEdge g × Address Unit g (trimOffers os ban) B)) × Rep

def scopedReplayClockPhysical (ban : Finset Offer)
    (q : ScopedReplayClock g os B ban Rep) : OfferType os×Rep :=
  (match q.1 with
    | .inl T => T
    | .inr (_,a) => thinType ban a.2,q.2)

set_option maxHeartbeats 4100000 in
theorem actual_clean_old_scoped_keys_match_physical_types_and_leave_untouched_lanes
    (hinit : ∀ T∈os,Eligible g T)
    {seed : Finset Edge} {seen : Finset ℕ}
    {xs : List (Action (Call Root g os B) (Address Root g os B))}
    {roots : Set (Call Root g os B)}
    (h : Chronology (actualPresentation Root g os B hinit) seen xs)
    (hc : Causal nextCall (roots,∅) xs)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hAll : within seen g.toFinset=seed)
    (hRoots : ∀ c∈roots,(physicalCall c).focus⊆seed)
    (ban : Finset Offer) (hBan : ∀ T∈os,T∈ban↔faceEdges T⊆seed)
    (hClean : extraSnapshot (actualPresentation Root g os B hinit) seed seen xs=∅)
    (parts : J→List (Action (Call Root g os B) (Address Root g os B)))
    (rs : J→Call Root g os B) (hParts : ∀ j,parts j⊆xs)
    (hR : ∀ j,(physicalCall (rs j)).focus⊆seed)
    (hW : ∀ j,(rs j).history.back=[] ∧ (rs j).parent=none)
    (hLocal : ∀ j,Causal nextCall ({rs j},∅) (parts j))
    (hB : 0<B) (hDepth : ∀ j c o,Action.invoke c o∈parts j → c.history.back.length<B)
    (job : I→J) (caller : I→Call Root g os B) (a : I→Address Root g os B) (rep : I→Rep)
    (hRead : ∀ i,Action.read (caller i) (a i)∈parts (job i)) :
    let P := actualPresentation Root g os B hinit
    ∃ key : I→ScopedReplayClock g os B ban Rep,
      (∀ i,scopedReplayClockPhysical ban (key i)=((a i).2,rep i)) ∧
      (∀ i j,key i=key j ↔ ((a i).2,rep i)=((a j).2,rep j)) ∧
      (∀ i, (a i).2.val∈ban →
        key i=(.inl (a i).2,rep i)) ∧
      (∀ i e o s,key i=(.inr (e,o),s) →
        oldTouchedConePort P seed {rs (job i)} (parts (job i)) e.val) ∧
      ∀ e : HostEdge g, (∀ j,¬oldTouchedConePort P seed {rs j} (parts j) e.val) →
        ∀ i o s,key i≠(.inr (e,o),s) := by
  classical
  intro P
  have hs : seed⊆within seen g.toFinset := hAll ▸ Finset.Subset.rfl
  have hHost (T : Offer) (hT : T∈os) : faceEdges T⊆g.toFinset :=
    fun e he=>List.mem_toFinset.mpr ((eligible_iff_edges.mp (hinit T hT)) e (mem_faceEdges.mp he))
  let L := h.birthLog P hHost hCanon hs
  let F := birthLogBoundaryForest L (L.repairMarks os.toFinset)
  have hOff (i : I) (hi : (a i).2.val∉ban) :
      ∃ e : HostEdge g,oldTouchedConePort P seed {rs (job i)} (parts (job i)) e.val ∧
        ∀ f∈(physicalCall (caller i)).focus,f∈faceEdges (a i).2.val → F.nearestCore f=e.val := by
    obtain ⟨e,hTouch,_,_,hOwn⟩ := actual_clean_offcore_read_has_canonical_deep_logical_port
      hinit h hc (hParts (job i)) hCanon hAll hRoots ban hBan hClean (rs (job i))
        (hR (job i)) (hW (job i)) (hLocal (job i)) hB (hDepth (job i))
        (caller i) (a i) (hRead i) hi
    exact ⟨e,hTouch,hOwn⟩
  let port (i : I) (hi : (a i).2.val∉ban) := (hOff i hi).choose
  let key (i : I) : ScopedReplayClock g os B ban Rep :=
    (if hi : (a i).2.val∈ban then .inl (a i).2
      else .inr (port i hi,logicalPrivateAddress ban (port i hi) (a i) hi),rep i)
  have hRaw (i : I) : scopedReplayClockPhysical ban (key i)=((a i).2,rep i) := by
    by_cases hi : (a i).2.val∈ban
    · simp [scopedReplayClockPhysical,key,hi]
    · simp [scopedReplayClockPhysical,key,hi,logicalPrivateAddress,thin_trimmedPresentType]
  have hHas (i : I) (e : HostEdge g) (o : Address Unit g (trimOffers os ban) B) (s : Rep)
      (hi : key i=(.inr (e,o),s)) :
      oldTouchedConePort P seed {rs (job i)} (parts (job i)) e.val := by
    by_cases hj : (a i).2.val∈ban
    · simp [key,hj] at hi
    · simp only [key,dite_eq_right hj,Prod.mk.injEq,Sum.inr.injEq] at hi
      have hPort : port i hj=e := hi.1.1
      exact hPort ▸ (hOff i hj).choose_spec.1
  refine ⟨key,hRaw,?_,fun i hi=>by simp [key,hi],hHas,?_⟩
  · intro i j
    constructor
    · intro hK
      exact (hRaw i).symm.trans ((congrArg (scopedReplayClockPhysical ban) hK).trans (hRaw j))
    · intro hK
      have hT : (a i).2=(a j).2 := congrArg Prod.fst hK
      have hR' : rep i=rep j := congrArg Prod.snd hK
      have hT' : (a i).2.val=(a j).2.val := congrArg Subtype.val hT
      by_cases hi : (a i).2.val∈ban
      · have hj := hT' ▸ hi
        simp [key,hj,hT,hR']
      · have hj : (a j).2.val∉ban := hT' ▸ hi
        have hi' := hParts (job i) (hRead i)
        have hj' := hParts (job j) (hRead j)
        have hCatI := (h.read_focus_known_at_end P hi').1
        have hCatJ := (h.read_focus_known_at_end P hj').1
        obtain ⟨f,hf,hFT⟩ := (P.sound (caller i) (a i) hCatI).2.2
        obtain ⟨e,he,hET⟩ := (P.sound (caller j) (a j) hCatJ).2.2
        have heq : f=e := by
          by_contra hn
          have hEx := preplanted_private_distinct_reads_force_extra P hHost h hc hCanon hAll hRoots
            os.toFinset ban (fun _=>List.mem_toFinset.mpr) (fun T hT=>(hBan T hT).mpr) hi' hj'
            hf he (mem_faceEdges.mpr hFT) (mem_faceEdges.mpr hET) hn hT' hj
          rw [hClean] at hEx
          simp at hEx
        have hLanes : port i hi=port j hj := Subtype.ext
          (((hOff i hi).choose_spec.2 f hf (mem_faceEdges.mpr hFT)).symm.trans
            ((congrArg F.nearestCore heq).trans ((hOff j hj).choose_spec.2 e he (mem_faceEdges.mpr hET))))
        have hAddr := actual_clean_raw_identity_gives_one_logical_address hinit h hc
          (hParts (job i)) (hParts (job j)) hCanon hAll hRoots ban hBan hClean
          (rs (job i)) (rs (job j)) (hR (job i)) (hR (job j)) (hW (job i)).1 (hW (job j)).1
          (hLocal (job i)) (hLocal (job j)) (hDepth (job i)) (hDepth (job j))
          (hRead i) (hRead j) hi hj hT' (port i hi)
        simp only [key,dite_eq_right hi,dite_eq_right hj,Prod.mk.injEq,Sum.inr.injEq]
        exact ⟨⟨hLanes,hAddr.trans (congrArg (fun u=>logicalPrivateAddress ban u (a j) hj) hLanes)⟩,hR'⟩
  · intro e he i o s he'
    exact he (job i) (hHas i e o s he')

end
end JSP960.TrueFourCycle

