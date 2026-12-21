module

public import BookJointSurvivalReset
@[expose] public section

/-! Reset the retained physical scans on a smaller offered catalogue.
Their original logical root history is not part of a timed certificate. -/

namespace JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open scoped List

noncomputable local instance : DecidableEq Offer := Classical.decEq _
variable {g : Graph} {os : List Offer} {Root₁ Root₂ : Type*} {L₁ L₂ : ℕ}

noncomputable def trimOffers (os : List Offer) (ban : Finset Offer) : List Offer :=
  os.filter (fun T => decide (T ∉ ban))

theorem mem_trim_iff (os : List Offer) (ban : Finset Offer) (T : Offer) :
    T ∈ trimOffers os ban ↔ T ∈ os ∧ T ∉ ban := by
  simp only [trimOffers,List.mem_filter,decide_eq_true_eq]

noncomputable def thinType {os : List Offer} (ban : Finset Offer) (T : OfferType (trimOffers os ban)) :
    OfferType os :=
  ⟨T.val,List.mem_toFinset.mpr (((mem_trim_iff os ban T.val).mp (List.mem_toFinset.mp T.2)).1)⟩

noncomputable def trimCatalog (ban : Finset Offer) (c : Call Root₁ g os L₁) :
    List (Address Root₁ g os L₁) :=
  (catalog c).filter (fun o => decide (o.2.val ∉ ban))

def TrimMatch (ban : Finset Offer) (c : Call Root₁ g os L₁)
    (d : Call Root₂ g (trimOffers os ban) L₂) : Prop :=
  (physicalCall c).focus = (physicalCall d).focus ∧
    ∀ T : Offer, T ∉ ban →
      ((physicalCall c).parent = some T ↔ (physicalCall d).parent = some T)

theorem canonical_catalog_nodup_here {Root : Type*} {os : List Offer} {L : ℕ}
    (c : Call Root g os L) : (catalog c).Nodup := by
  classical
  unfold catalog
  exact ((Finset.nodup_toList _).filter _).map (fun _ _ h => congrArg Prod.snd h)

theorem trimCatalog_member (ban : Finset Offer)
    (c : Call Root₁ g os L₁) (T : OfferType os) :
    T ∈ (trimCatalog ban c).map Prod.snd ↔
      T.val ∉ ban ∧ candidate (physicalCall c).focus (physicalCall c).parent T.val := by
  simp only [trimCatalog,List.mem_map,List.mem_filter,decide_eq_true_eq,catalog_mem]
  constructor
  · rintro ⟨o,⟨hC,hB⟩,he⟩
    exact ⟨he ▸ hB,he ▸ hC.2⟩
  · rintro ⟨hB,hC⟩
    exact ⟨(c,T),⟨⟨rfl,hC⟩,hB⟩,rfl⟩

theorem reducedCatalog_member (ban : Finset Offer)
    (d : Call Root₂ g (trimOffers os ban) L₂) (T : OfferType os) :
    T ∈ (catalog d).map (fun o => thinType ban o.2) ↔
      T.val ∉ ban ∧ candidate (physicalCall d).focus (physicalCall d).parent T.val := by
  constructor
  · intro hh
    obtain ⟨o,ho,hQ⟩ := List.mem_map.mp hh
    have hC := (catalog_mem.mp ho).2
    have hB : o.2.val ∉ ban :=
      ((mem_trim_iff os ban _).mp (List.mem_toFinset.mp o.2.2)).2
    have hE : o.2.val = T.val := congrArg Subtype.val hQ
    exact ⟨hE ▸ hB,hE ▸ hC⟩
  · rintro ⟨hB,hC⟩
    let x : OfferType (trimOffers os ban) := ⟨T.val,List.mem_toFinset.mpr
      ((mem_trim_iff os ban _).mpr ⟨List.mem_toFinset.mp T.2,hB⟩)⟩
    exact List.mem_map.mpr ⟨(d,x),catalog_mem.mpr ⟨rfl,hC⟩,Subtype.ext rfl⟩

theorem trimCatalog_type_perm (ban : Finset Offer)
    (c : Call Root₁ g os L₁) (d : Call Root₂ g (trimOffers os ban) L₂)
    (h : TrimMatch ban c d) :
    ((trimCatalog ban c).map Prod.snd).Perm ((catalog d).map (fun o => thinType ban o.2)) := by
  have hN : ((trimCatalog ban c).map Prod.snd).Nodup := by
    apply List.Nodup.map_on _ ((canonical_catalog_nodup_here c).filter _)
    intro x hx y hy he
    exact Prod.ext ((catalog_mem.mp (List.mem_of_mem_filter hx)).1.trans
      (catalog_mem.mp (List.mem_of_mem_filter hy)).1.symm) he
  have hM : ((catalog d).map (fun o => thinType ban o.2)).Nodup := by
    apply List.Nodup.map_on _ (canonical_catalog_nodup_here d)
    intro x hx y hy he
    have hVal : x.2.val = y.2.val := congrArg (fun T : OfferType os => T.val) he
    exact Prod.ext ((catalog_mem.mp hx).1.trans (catalog_mem.mp hy).1.symm) (Subtype.ext hVal)
  refine (List.perm_ext_iff_of_nodup hN hM).mpr ?_
  intro T
  rw [trimCatalog_member,reducedCatalog_member]
  apply and_congr_right
  intro hB
  unfold candidate
  rw [h.1]
  have he := (h.2 T.val hB).not
  tauto

theorem reduced_next_matches (ban : Finset Offer)
    (h₁ : ∀ T ∈ os, Eligible g T)
    (c : Call Root₁ g os L₁) (d : Call Root₂ g (trimOffers os ban) L₂)
    (h : TrimMatch ban c d)
    (o : Address Root₁ g os L₁) (p : Address Root₂ g (trimOffers os ban) L₂)
    (ho : o ∈ trimCatalog ban c) (hp : p ∈ catalog d) (hKind : o.2 = thinType ban p.2) :
    TrimMatch ban (nextCall o) (nextCall p) := by
  let P := actualPresentation Root₁ g os L₁ h₁
  let Q := actualPresentation Root₂ g (trimOffers os ban) L₂
    (fun T hMem => h₁ T ((mem_trim_iff os ban T).mp hMem).1)
  have hFocus := P.childFocus c o (List.mem_of_mem_filter ho)
  have hFocus' := Q.childFocus d p hp
  have hParent := P.childParent c o (List.mem_of_mem_filter ho)
  have hParent' := Q.childParent d p hp
  have hE : o.2.val = p.2.val := congrArg Subtype.val hKind
  constructor
  · change (P.data (P.next o)).focus = (Q.data (Q.next p)).focus
    change (P.kind o) = (Q.kind p) at hE
    rw [hFocus,hFocus',hE]
    exact congrArg (fun f => (Q.kind p).edges.toFinset \ f) h.1
  · intro T _ 
    change (P.data (P.next o)).parent = some T ↔ (Q.data (Q.next p)).parent = some T
    rw [hParent,hParent',show P.kind o = Q.kind p from hE]

theorem timed_trim_reset {V : Type*} [LinearOrder V]
    (ban : Finset Offer) (hh : ∀ T ∈ os, Eligible g T)
    (prio : OfferType os → V) (hPrio : Function.Injective prio)
    (n : ℕ) (t : V)
    (c : Call Root₁ g os L₁) (d : Call Root₂ g (trimOffers os ban) L₂)
    (h : TrimMatch ban c d) :
    let a := timed (fun o => prio o.2) (trimCatalog ban) nextCall n c t
    let b := timed (fun o => prio (thinType ban o.2)) catalog nextCall n d t
    ((reads a.1).map Prod.snd).Perm ((reads b.1).map (fun o => thinType ban o.2)) ∧ a.2 = b.2 := by
  exact timed_physical_relabel prio hPrio Prod.snd (fun o => thinType ban o.2)
    (trimCatalog ban) catalog nextCall nextCall (TrimMatch ban)
    (trimCatalog_type_perm ban) (fun c d h o ho p hp he => reduced_next_matches ban hh c d h o p ho hp he)
    n c d h t

theorem fresh_root_matches_banned_parent (ban : Finset Offer)
    (c : Call Root₁ g os L₁) (d : Call Root₂ g (trimOffers os ban) L₂)
    (hF : (physicalCall c).focus = (physicalCall d).focus)
    (hOld : (physicalCall c).parent = none ∨ ∃ T ∈ ban, (physicalCall c).parent = some T)
    (hNew : (physicalCall d).parent = none) : TrimMatch ban c d := by
  refine ⟨hF,?_⟩
  intro T hT
  rw [hNew]
  rcases hOld with hn | ⟨p,hP,hOld⟩
  · simp [hn]
  · rw [hOld]
    constructor
    · intro he
      exact (hT ((Option.some.inj he) ▸ hP)).elim
    · simp

end JSP960.BookJointSurvival.Timeline
