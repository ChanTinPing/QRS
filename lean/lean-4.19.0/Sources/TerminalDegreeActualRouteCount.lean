module

public import TerminalDegreeMarkedSuffix
public import TerminalDegreePrivateMarkedPath
@[expose] public section

/-! The unrestricted early part of a long witness is counted only by
its actual catalogue budget. The prescribed old label is paid solely
by the last fixed window, after the boundary labels are fixed. -/
namespace JSP960.TerminalDegreeAdaptive
open Finset JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookPrivateCavity
open JSP960.BookSingleSurvival Catalog Visits LongBin PriorCompetition
noncomputable section
variable {R : Type*} {g : Graph} {os : List Offer} {L : ℕ}
local instance : DecidableEq Offer := Classical.decEq _

theorem degree_append_route_iff (c : Call R g os L) (a b : List (OfferType os)) :
    a++b∈routes c (a.length+b.length) ↔
      a∈routes c a.length ∧ b∈routes (follow c a) b.length := by
  classical
  induction a generalizing c with
  | nil => simp [routes,follow]
  | cons q a ih =>
    have hLen : (q::a).length+b.length=a.length+b.length+1 := by simp; omega
    rw [hLen]
    simp only [List.cons_append,routes,mem_biUnion,mem_image,List.mem_toFinset,
      List.cons.injEq,List.length_cons,follow]
    constructor
    · rintro ⟨o,ho,p,hp,heq,rfl⟩
      have hh := (catalog_mem.mp ho).1
      obtain ⟨u,T⟩:=o
      change u=c at hh
      subst u
      change T=q at heq
      subst T
      have hq := (ih (nextCall (c,q))).mp hp
      exact ⟨⟨_,ho,_,hq.1,rfl,rfl⟩,hq.2⟩
    · rintro ⟨⟨o,ho,p,hp,heq,rfl⟩,hb⟩
      have hh := (catalog_mem.mp ho).1
      obtain ⟨u,T⟩:=o
      change u=c at hh
      subst u
      change T=q at heq
      subst T
      exact ⟨_,ho,_,(ih (nextCall (c,q))).mpr ⟨hp,hb⟩,rfl,rfl⟩

/-- Insert the real conditional suffix count, uniform over all legal
prefix words with their frozen boundary. Multiplicities are dealt with
by a union, not an unproved independence claim. -/
theorem degree_route_count_from_frozen_suffix
    (c : Call R g os L) (a b M : ℕ)
    (S : Finset (List (OfferType os))) (suffix : List (OfferType os)→Finset (List (OfferType os)))
    (hS : S⊆routes c (a+b))
    (hSuffix : ∀ p∈S,p.drop a∈suffix (p.take a))
    (hCap : ∀ pre∈routes c a,(suffix pre).card≤M) :
    S.card≤(routes c a).card*M := by
  classical
  let Bin := fun pre=> (suffix pre).image (fun post=>pre++post)
  have hCover : S⊆(routes c a).biUnion Bin := by
    intro p hp
    have hP := hS hp
    have hl : p.length=a+b := route_length c (a+b) p hP
    have hl₁ : (p.take a).length=a := by simp [List.length_take,hl]
    have hl₂ : (p.drop a).length=b := by simp [hl]
    have hh : p.take a++p.drop a∈routes c ((p.take a).length+(p.drop a).length) := by
      rw [List.take_append_drop,hl₁,hl₂]
      exact hP
    have hTake := (degree_append_route_iff c (p.take a) (p.drop a)).mp hh
    refine mem_biUnion.mpr ⟨p.take a,?_ ,mem_image.mpr ⟨p.drop a,hSuffix p hp,List.take_append_drop ..⟩⟩
    simpa only [hl₁] using hTake.1
  calc
    _≤((routes c a).biUnion Bin).card := card_le_card hCover
    _≤∑ pre∈routes c a,(Bin pre).card := card_biUnion_le
    _≤∑ _pre∈routes c a,M := sum_le_sum (fun pre hp=>card_image_le.trans (hCap pre hp))
    _=_ := by simp [mul_comm]

#print axioms degree_append_route_iff
#print axioms degree_route_count_from_frozen_suffix
end
end JSP960.TerminalDegreeAdaptive
