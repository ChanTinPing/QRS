module

public import TerminalDegreeActualRouteCount
@[expose] public section

/-! The unrestricted prefix of the three-part path is paid only once
in its actual candidate catalogue. A partially observed stem spawns
no nonempty arm in the old prefix. -/
namespace JSP960.TerminalDegreeAdaptive
open Finset JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookJointSurvival
open JSP960.BookSingleSurvival Catalog Visits PriorCompetition LongBin SeedAndAncestors PathLayout
open JSP960.BookPrivateCavity
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {R : Type*} {g : Graph} {os : List Offer} {L : ℕ}
local instance : DecidableEq (Address R g os L) := Classical.decEq _

def degreeForkPrefixes (c : Call R g os L) (a b e : ℕ) :
    Finset (List (OfferType os)×List (OfferType os)×List (OfferType os)) :=
  (routes c a).biUnion (fun p=>
    (routes (follow c p) b).biUnion (fun q=>
      (routes (follow c p) e).image (fun s=>(p,q,s))))

theorem degree_mem_fork_prefixes (c : Call R g os L) (a b e : ℕ)
    (p q s : List (OfferType os)) :
    (p,q,s)∈degreeForkPrefixes c a b e ↔
      p∈routes c a ∧ q∈routes (follow c p) b ∧ s∈routes (follow c p) e := by
  classical
  simp [degreeForkPrefixes, eq_comm, and_left_comm]

theorem degree_regular_on_route
    (hi : ∀ T∈os,Eligible g T) (c : Call R g os L)
    (hReg : Regular (physicalCall c)) (k : ℕ)
    (p : List (OfferType os)) (hp : p∈routes c k) : Regular (physicalCall (follow c p)) := by
  induction k generalizing c p with
  | zero =>
    have h : p=[] := by simpa [routes] using hp
    simpa [h,follow] using hReg
  | succ k ih =>
    obtain ⟨o,ho,hf⟩:=mem_biUnion.mp hp
    obtain ⟨q,hq,rfl⟩:=mem_image.mp hf
    have hoc := (catalog_mem.mp (List.mem_toFinset.mp ho)).1
    obtain ⟨v,T⟩:=o
    change v=c at hoc
    subst v
    change Regular (physicalCall (follow (nextCall (c,T)) q))
    exact ih _ (next_regular hi hReg (List.mem_toFinset.mp ho)) q hq

theorem degree_fork_prefixes_card
    (hw : ∀ a∈os.toFinset,Eligible g a)
    (c : Call R g os L) (hc : Regular (physicalCall c))
    (M : ℕ) (hM : ∀ e : HostEdge g,((physicalCatalog g os.toFinset hw).offers e).card≤M)
    (a b e : ℕ) : (degreeForkPrefixes c a b e).card≤(2*M)^(a+b+e) := by
  classical
  let d := 2*M
  unfold degreeForkPrefixes
  calc
    _≤∑ p∈routes c a,((routes (follow c p) b).biUnion
      (fun q=>(routes (follow c p) e).image (fun s=>(p,q,s)))).card := card_biUnion_le
    _≤∑ _∈routes c a,d^b*d^e := by
      apply sum_le_sum
      intro p hp
      have hR := degree_regular_on_route (fun T h=>hw T (List.mem_toFinset.mpr h)) c hc a p hp
      refine card_biUnion_le.trans ?_
      calc
        _≤∑ _∈routes (follow c p) b,d^e :=
          sum_le_sum fun _ _=>card_image_le.trans (route_count hw _ hR M hM e)
        _=(routes (follow c p) b).card*d^e := by simp
        _≤d^b*d^e := Nat.mul_le_mul_right _ (route_count hw _ hR M hM b)
    _=(routes c a).card*(d^b*d^e) := by simp
    _≤d^a*(d^b*d^e) := Nat.mul_le_mul_right _ (route_count hw _ hc M hM a)
    _=_ := by simp [d,pow_add,mul_assoc]

theorem degree_route_take
    (c : Call R g os L) (p : List (OfferType os)) (k : ℕ)
    (hp : p∈routes c p.length) : p.take k∈routes c (min k p.length) := by
  have h := degree_append_route_iff c (p.take k) (p.drop k)
  have hh : p.take k++p.drop k∈routes c ((p.take k).length+(p.drop k).length) := by
    simpa only [←List.length_append,List.take_append_drop] using hp
  simpa only [List.length_take] using (h.mp hh).1

theorem degree_fork_clipped_prefix
    (c : Call R g os L) (p q s : List (OfferType os))
    (hp : p∈routes c p.length) (hq : q∈routes (follow c p) q.length)
    (hs : s∈routes (follow c p) s.length) (k : ℕ) :
    let A := min k p.length
    let B := min (k-p.length) q.length
    let C := min (k-p.length-q.length) s.length
    let u := p.take A
    let v := q.take B
    let w := s.take C
    (u,v,w)∈degreeForkPrefixes c A B C ∧
    (p++q).take k=u++v ∧
    (p++s).take (min k p.length+(k-p.length-q.length))=u++w ∧
    (p++q++s).take k=u++v++w ∧
    A+B+C=min k (p.length+q.length+s.length) := by
  classical
  dsimp only
  have hP' : p.take (min k p.length)=p.take k := by rw [←List.take_take,List.take_length]
  have hQ' : q.take (min (k-p.length) q.length)=q.take (k-p.length) := by
    rw [←List.take_take,List.take_length]
  have hS' : s.take (min (k-p.length-q.length) s.length)=s.take (k-p.length-q.length) := by
    rw [←List.take_take,List.take_length]
  rw [hP',hQ',hS']
  refine ⟨(degree_mem_fork_prefixes ..).mpr ⟨degree_route_take c p k hp,?_,?_⟩,?_,?_,?_,?_⟩
  · by_cases h : p.length≤k
    · rw [List.take_of_length_le h]
      exact degree_route_take _ _ _ hq
    · simp [show k-p.length=0 by omega,routes]
  · by_cases h : p.length≤k
    · rw [List.take_of_length_le h]
      exact degree_route_take _ _ _ hs
    · simp [show k-p.length-q.length=0 by omega,routes]
  · exact List.take_append
  · by_cases hk : k≤p.length
    · have h0 : k-p.length-q.length=0 := by omega
      rw [min_eq_left hk,h0,Nat.add_zero,List.take_append_of_le_length hk,List.take_zero,List.append_nil]
    · have hk' : p.length≤k := by omega
      have hLen : p.length ≤ p.length+(k-p.length-q.length) := by omega
      rw [min_eq_right hk',List.take_append,List.take_of_length_le hk',
        List.take_of_length_le hLen,show p.length+(k-p.length-q.length)-p.length=k-p.length-q.length by omega]
  · rw [List.take_append,List.take_append,List.length_append,Nat.sub_sub]
  · omega

#print axioms degree_fork_prefixes_card
#print axioms degree_fork_clipped_prefix
end
end JSP960.TerminalDegreeAdaptive
