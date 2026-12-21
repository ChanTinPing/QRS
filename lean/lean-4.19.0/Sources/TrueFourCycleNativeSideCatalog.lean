module

public import TrueFourCycleNativeSideWordProduct
public import BookPrivateCavityBannedPairIntegration
@[expose] public section

/-! In the effective private continuation a paid side cone starts at
a recorded caller, not necessarily at its attachment's original root.
Use the actual finite typed catalogue and its untruncated reverse address
to separate all later reads along branches of one attachment. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookSingleSurvival.Actual
open Set
open scoped List
noncomputable section

variable {R : Type*} {g : Graph} {os : List Offer} {B : ℕ}

def callStem (c : Call R g os B) : List (OfferType os) := c.history.back.reverse

def addressGateWord (a : Address R g os B) : List (OfferType os) := callStem a.1++[a.2]

inductive ForwardCatalogueRead (cat : Call R g os B→List (Address R g os B)) :
    Call R g os B→Address R g os B→Prop
  | read {c a} (h : a∈cat c) : ForwardCatalogueRead cat c a
  | invoke {c a b} (h : a∈cat c) (hCap : c.history.back.length<B)
      (hz : ForwardCatalogueRead cat (nextCall a) b) : ForwardCatalogueRead cat c b

theorem callStem_nextCall (c : Call R g os B) (a : Address R g os B)
    (hc : a.1=c) (hCap : c.history.back.length<B) :
    callStem (nextCall a)=callStem c++[a.2] := by
  change (a.1.history.push a.2).back.reverse=_
  rw [hc,History.push_back_of_lt _ _ hCap,List.reverse_cons,callStem]

theorem first_side_of_forward_catalogue_read
    {cat : Call R g os B→List (Address R g os B)}
    (hCat : ∀ c,cat c⊆catalog c)
    {c : Call R g os B} {a : Address R g os B}
    (h : ForwardCatalogueRead cat c a) :
    ∃ b∈cat c,callStem c++[b.2]<+:addressGateWord a := by
  induction h with
  | @read c a ha =>
    refine ⟨a,ha,?_⟩
    have hEq := (catalog_mem.mp (hCat c ha)).1
    unfold addressGateWord
    rw [hEq]
  | @invoke c a b ha hCap hb ih =>
    obtain ⟨z,_,hz⟩ := ih
    refine ⟨a,ha,?_⟩
    rw [←callStem_nextCall c a (catalog_mem.mp (hCat c ha)).1 hCap]
    exact (show callStem (nextCall a)<+:callStem (nextCall a)++[z.2] from ⟨[z.2],rfl⟩).trans hz

def trueSideChoices (cat : Call R g os B→List (Address R g os B))
    (c : Call R g os B) : Set (OfferType os) := {a | (c,a)∈cat c}

theorem read_forward_catalogue_lies_in_side_cone
    {cat : Call R g os B→List (Address R g os B)} (hCat : ∀ c,cat c⊆catalog c)
    {c : Call R g os B} {a : Address R g os B} (h : ForwardCatalogueRead cat c a) :
    addressGateWord a∈SideWordCone (callStem c) (trueSideChoices cat c) := by
  obtain ⟨b,hb,hW⟩ := first_side_of_forward_catalogue_read hCat h
  have he := (catalog_mem.mp (hCat c hb)).1
  refine ⟨b.2,?_,hW⟩
  change (c,b.2)∈cat c
  have hb' : (b.1,b.2)∈cat c := by simpa only [Prod.eta] using hb
  simpa only [he] using hb'

def retainedSideCatalog
    (gate : Set (List (OfferType os))) (c : Call R g os B) :
    List (Address R g os B) := by
  classical
  exact (catalog c).filter (fun a=>decide (∀ v∈gate,¬callStem c++[a.2]<+:v))

theorem retainedSideCatalog_subset (gate : Set (List (OfferType os))) (c : Call R g os B) :
    retainedSideCatalog gate c⊆catalog c := by
  classical
  intro a ha
  exact (List.mem_filter.mp ha).1

theorem retainedSideCatalog_avoids_gate
    {gate : Set (List (OfferType os))} {c : Call R g os B} {b : OfferType os}
    (hb : b∈trueSideChoices (retainedSideCatalog gate) c) :
    ∀ v∈gate,¬callStem c++[b]<+:v := by
  classical
  change (c,b)∈retainedSideCatalog gate c at hb
  have h := (List.mem_filter.mp hb).2
  exact of_decide_eq_true h

theorem retainedSideCatalog_avoids_retained_stem
    {gate : Set (List (OfferType os))} {c d : Call R g os B}
    (hCov : ∃ v∈gate,callStem d<+:v) {b : OfferType os}
    (hb : b∈trueSideChoices (retainedSideCatalog gate) c) :
    ¬callStem c++[b]<+:callStem d := by
  obtain ⟨v,hv,hW⟩ := hCov
  exact fun hp=>retainedSideCatalog_avoids_gate hb v hv (hp.trans hW)

variable {J : Type*} [Fintype J]

def continuingGateOffers (c : Call R g os B) (terminal : J→List (OfferType os)) :
    Finset (OfferType os) := by
  classical
  exact Finset.univ.filter (fun a=>∃ j,callStem c++[a]<+:terminal j)

theorem continuingGateOffers_card_le (c : Call R g os B) (terminal : J→List (OfferType os)) :
    (continuingGateOffers c terminal).card≤Fintype.card J := by
  classical
  let X := continuingGateOffers c terminal
  let f : X→J := fun a=>Classical.choose ((Finset.mem_filter.mp a.property).2)
  have hf (a : X) : callStem c++[a.val]<+:terminal (f a) :=
    Classical.choose_spec ((Finset.mem_filter.mp a.property).2)
  have hi : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    exact equal_single_extensions_of_prefix (hf a) (hab.symm ▸ hf b)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hi

theorem retainedSideCatalogue_offbranch_is_full
    {gate : Set (List (OfferType os))} {c d : Call R g os B} {a : OfferType os}
    (hNo : ∀ v∈gate,¬callStem c++[a]<+:v)
    (hd : callStem c++[a]<+:callStem d) :
    retainedSideCatalog gate d=catalog d := by
  classical
  unfold retainedSideCatalog
  apply List.filter_eq_self.mpr
  intro b _
  apply decide_eq_true
  intro v hv h
  exact hNo v hv (hd.trans
    ((show callStem d <+: callStem d++[b.2] from ⟨[b.2],rfl⟩).trans h))

theorem retained_side_singleton_siblings_disjoint
    {gate : Set (List (OfferType os))} {c d : Call R g os B}
    {e f : HostEdge g} (hne : e≠f) (he : c.focus={e}) (hf : d.focus={f})
    (T : OfferType os) (hp : c.parent=some T)
    (hE : e.val∈faceEdges T.val) (hF : f.val∈faceEdges T.val) :
    Disjoint (trueSideChoices (retainedSideCatalog gate) c)
      (trueSideChoices (retainedSideCatalog gate) d) := by
  classical
  rw [Set.disjoint_left]
  intro a ha hb
  have hc := (catalog_mem.mp (retainedSideCatalog_subset gate c ha)).2
  have hd := (catalog_mem.mp (retainedSideCatalog_subset gate d hb)).2
  have hh (c' : Call R g os B) (f' : HostEdge g) (hF : c'.focus={f'})
      (h : candidate (physicalCall c').focus (physicalCall c').parent a.val) :
      f'.val∈faceEdges a.val := by
    obtain ⟨x,hx,hXa⟩ := h.2
    have hh : x=f'.val := by simpa [physicalCall,physicalFocus,hF] using hx
    exact mem_faceEdges.mpr (hh ▸ hXa)
  have heq : a.val=T.val := offer_eq_of_two_edges
    (fun h=>hne (Subtype.ext h)) (hh c e he hc) (hh d f hf hd) hE hF
  exact hc.1 (by simp [physicalCall,hp,heq])

end
end JSP960.TrueFourCycle

