module

public import TrueFourCycleNativePrivateStemChain
public import TrueFourCycleNativeInitialFreshPrice
@[expose] public section

/-! Geometry for the all-fresh chart: the paid named rows each
use distinct singleton tags. The private part uses one genuine
pivotal word, whose enrolled child stems have distinct positive
lengths. The common pivot is pinned rather than charged as a
successful child. All cones and all declared pins share one key
space; replica selectors may depend on the whole witness code. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Visits
open JSP960.BookSingleSurvival.PreparedCalibration
open JSP960.BookSingleSurvival.CompetitionCones JSP960.BookSingleSurvival.CompetitionConditioning
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open Set MeasureTheory
open scoped List ENNReal BigOperators
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {g : Graph} {os : List Offer} {B : ℕ} (ban : Finset Offer)
local notation "Addr" => Address (HostEdge g) g (trimOffers os ban) B
local notation "Cl" => Call (HostEdge g) g (trimOffers os ban) B

def initialFreshRows {J K : Type*}
    (tag : J→HostEdge g) (extTag : HostEdge g)
    (a : K→Address Unit g (trimOffers os ban) B) : J⊕K→Cl :=
  Sum.elim (fun j=>rootCall (tag j) {tag j}) (fun k=>attachCallTag extTag (nextCall (a k)))

theorem initial_fresh_rows_distinct_stems {J K : Type*}
    (tag : J→HostEdge g) (hTag : Function.Injective tag) (extTag : HostEdge g)
    (a : K→Address Unit g (trimOffers os ban) B)
    (hPos : ∀ k,0<(callStem (nextCall (a k))).length)
    (hDepth : Function.Injective (fun k=>(callStem (nextCall (a k))).length)) :
    ∀ i j,
      (initialFreshRows ban tag extTag a i).root=(initialFreshRows ban tag extTag a j).root→
      callStem (initialFreshRows ban tag extTag a i)=callStem (initialFreshRows ban tag extTag a j)→i=j := by
  intro i j ht hS
  cases i with
  | inl i =>
    cases j with
    | inl j => exact congrArg Sum.inl (hTag ht)
    | inr j =>
      have h := congrArg List.length hS
      change (0:ℕ)=(callStem (nextCall (a j))).length at h
      exact ((Nat.ne_of_gt (hPos j)) h.symm).elim
  | inr i =>
    cases j with
    | inl j =>
      have h := congrArg List.length hS
      change (callStem (nextCall (a i))).length=0 at h
      exact ((Nat.ne_of_gt (hPos i)) h).elim
    | inr j => exact congrArg Sum.inr (hDepth (congrArg List.length hS))

theorem initial_fresh_rows_have_terminal_prefixes {J K : Type*}
    (tag : J→HostEdge g) (extTag : HostEdge g)
    (a : K→Address Unit g (trimOffers os ban) B)
    (ter : HostEdge g→List (OfferType (trimOffers os ban)))
    (hT : ∀ k,callStem (nextCall (a k))<+:ter extTag) :
    ∀ j,∃ w∈({ter (initialFreshRows ban tag extTag a j).root} :
        Set (List (OfferType (trimOffers os ban)))), callStem (initialFreshRows ban tag extTag a j)<+:w := by
  intro j
  refine ⟨_,rfl,?_⟩
  cases j with
  | inl j =>
    change []<+:ter (tag j)
    exact List.nil_prefix
  | inr k => exact hT k

theorem initial_fresh_rows_tagged_geometry {J I : Type*}
    (c : J→Cl) (ter : HostEdge g→List (OfferType (trimOffers os ban))) (own : I→J) (row : I→Addr)
    (hC : ∀ i,row i∈retainedSideCatalog {ter (c (own i)).root} (c (own i)))
    (hR : ∀ i j,own i=own j → row i=row j → i=j)
    (hStem : ∀ j,callStem (c j)<+:ter (c j).root)
    (hOne : ∀ i j,(c i).root=(c j).root→callStem (c i)=callStem (c j)→i=j) :
    Pairwise (fun i j=>Disjoint (Cone (row i)) (Cone (row j))) := by
  exact tagged_retained_candidate_cones_disjoint own c (fun tag=>{ter tag}) row hC hR
    (fun j=>⟨ter (c j).root,rfl,hStem j⟩) (fun i j hn ht hs=>(hn (hOne i j ht hs)).elim)

theorem initial_fresh_pins_avoid_tagged_cones {J I P : Type*}
    (c : J→Cl) (ter : HostEdge g→List (OfferType (trimOffers os ban))) (own : I→J) (row : I→Addr)
    (hC : ∀ i,row i∈retainedSideCatalog {ter (c (own i)).root} (c (own i)))
    (pin : P→EffectiveScopedBase g os B ban)
    (hPin : ∀ p e a,pin p=.inr (e,a)→addressGateWord a<+:ter e) :
    ∀ p i q,q∈Cone (row i) → pin p≠.inr (q.1.root,unitAddressOfTagged q) := by
  intro p i q hQ hEq
  have hCaller := (catalog_mem.mp (retainedSideCatalog_subset _ _ (hC i))).1
  have hTag : q.1.root=(c (own i)).root := hQ.1.trans (congrArg Call.root hCaller)
  have hP := hPin _ _ _ hEq
  have hp : addressGateWord q<+:ter (c (own i)).root := by change addressGateWord q<+:_ at hP; rwa [hTag] at hP
  unfold Cone at hQ
  obtain ⟨_,hW⟩ := hQ
  have hW' : addressGateWord (row i)<+:addressGateWord q := hW
  have hA : (row i).2∈trueSideChoices
      (retainedSideCatalog {ter (c (own i)).root}) (c (own i)) := by
    change (c (own i),(row i).2)∈retainedSideCatalog {ter (c (own i)).root} (c (own i))
    have hEq' : (c (own i),(row i).2)=row i := Prod.ext hCaller.symm rfl
    rw [hEq']
    exact hC i
  have hStop := retainedSideCatalog_avoids_gate hA _ (by rfl : ter (c (own i)).root∈
    ({ter (c (own i)).root} : Set (List (OfferType (trimOffers os ban)))))
  apply hStop
  have h := hW'.trans hp
  unfold addressGateWord at h
  rwa [hCaller] at h

end
end JSP960.TrueFourCycle

