module

public import TrueFourCycleNativeRoutedPrivatePaths
public import TrueFourCycleNativeFreshEventAdmission
@[expose] public section

/-! A truly positive routed named call provides the full-horizon
failure of the private row rooted at each of its focused physical
resources. The comparison uses the correct tagged private bank
even on an initially defective core. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Visits
open JSP960.BookSingleSurvival.Eager JSP960.BookSingleSurvival.Replay
open JSP960.BookSingleSurvival.CompetitionConditioning
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open Set
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B : ℕ}

set_option maxHeartbeats 2800000 in
theorem routed_named_positive_call_pays_each_private_resource_row
    (hw : ∀ T∈os.toFinset,Eligible g T) (ban : Finset Offer)
    (c : Call Root g os B) (hc : supportedFocus c)
    (hPar : c.parent=none ∨ ∃ T,c.parent=some T ∧ T.val∈ban)
    (get : EffectiveScopedBase g os B ban→ℝ)
    (s : ℝ) (k : ℕ)
    (hPass : (timed (get∘realRoutedEffectiveKey (Root:=Root) ban)
      (realRoutedEffectiveCatalogue ban) (realRoutedEffectiveNext ban)
      (k+1) (.inl c) s).2=true)
    (e : HostEdge g) (he : e∈c.focus)
    (row : List (Address Unit g (trimOffers os ban) B))
    (hRow : row⊆catalog (rootCall () {e})) :
    privateRowPass row k s (fun a=>get (.inr (e,a))) := by
  classical
  let cat := realRoutedEffectiveCatalogue (Root:=Root) (g:=g) (os:=os) (B:=B) ban
  let next := realRoutedEffectiveNext (Root:=Root) (g:=g) (os:=os) (B:=B) ban
  let p := get∘realRoutedEffectiveKey (Root:=Root) ban
  have hAll := (timed_succ_bit_iff_all_earlier_reject p cat next k (.inl c) s).mp hPass
  apply (private_row_pass_iff row k s _).mpr
  intro a ha hat
  have hCat := hRow ha
  rcases a with ⟨b,u⟩
  have hB := (catalog_mem.mp hCat).1
  change b=rootCall () {e} at hB
  subst b
  let T := thinType ban u
  have hU : T.val∉ban :=
    ((mem_trim_iff os ban u.val).mp (List.mem_toFinset.mp u.property)).2
  have hu : e.val∈faceEdges T.val := by
    obtain ⟨f,hf,hW⟩ := (catalog_mem.mp hCat).2.2
    have hE : f=e.val := by
      simpa [rootCall,physicalCall,physicalFocus] using hf
    exact mem_faceEdges.mpr (hE ▸ hW)
  have hp' : some T.val≠(physicalCall c).parent := by
    rcases hPar with hP|⟨V,hP,hV⟩
    · simp [physicalCall,hP]
    · intro h
      have hEq : T.val=V.val := by simpa [physicalCall,hP] using h
      exact hU (hEq.symm ▸ hV)
  have hh : (c,T)∈catalog c :=
    catalog_mem.mpr ⟨rfl,hp',e.val,(physicalFocus_mem_iff c e).mpr he,mem_faceEdges.mp hu⟩
  obtain ⟨f,_,_,hOwner,hUnique⟩ := effective_first_owner_is_the_true_focus hw c hc T hh
  have hE : e=f := hUnique e he hu
  have heq : effectiveEntryAddress (B:=B) ban e T hU=(rootCall () {e},u) :=
    Prod.ext rfl (Subtype.ext rfl)
  have hNext : realRoutedCoreAddress ban (c,T)=.inr (e,(rootCall () {e},u)) := by
    have hOwner' : effectiveActualFirstOwner (c,T)=some e := hOwner.trans (congrArg some hE.symm)
    simp [realRoutedCoreAddress,hU,hOwner',heq]
  have hReach : (.inr (e,(rootCall () {e},u)) : RealRoutedEffectiveAddress Root g os ban B)∈cat (.inl c) :=
    List.mem_map.mpr ⟨(c,T),hh,hNext⟩
  let b : Address Unit g (trimOffers os ban) B := (rootCall () {e},u)
  have hWrong := hAll (.inr (e,b)) hReach hat
  have hc' := routed_effective_private_branch_reads_the_tagged_tape (Root:=Root) ban get e (nextCall b)
    k (get (.inr (e,b)))
  change (timed p cat next k (.inr (e,nextCall b)) (get (.inr (e,b)))).2=false at hWrong
  have hFalse := hc'.symm.trans hWrong
  change ((scanner (catalog∘nextCall) k (get (.inr (e,b))) (catalog (nextCall b))).run
    (fun a : Address Unit g (trimOffers os ban) B=>get (.inr (e,a)))).2=false
  rw [←congrArg Prod.snd (scannerVisits_replays (catalog∘nextCall)
    (fun a : Address Unit g (trimOffers os ban) B=>get (.inr (e,a))) k (get (.inr (e,b))) (catalog (nextCall b))),
    ←congrArg Prod.snd (timed_forget (fun a : Address Unit g (trimOffers os ban) B=>get (.inr (e,a)))
      catalog nextCall k (nextCall b) (get (.inr (e,b))))]
  exact hFalse

end
end JSP960.TrueFourCycle

