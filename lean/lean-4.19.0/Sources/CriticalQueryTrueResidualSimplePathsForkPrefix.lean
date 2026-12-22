module

public import TerminalDegreeForkLayerCount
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

def p3ForkPrefixes (c u : Call R g os L) (a b e : ℕ) :
    Finset (List (OfferType os)×List (OfferType os)×List (OfferType os)) :=
  (routes c a).biUnion (fun p=>
    (routes (follow c p) b).biUnion (fun q=>
      (routes (follow u p) e).image (fun s=>(p,q,s))))

theorem p3_mem_fork_prefixes (c u : Call R g os L) (a b e : ℕ)
    (p q s : List (OfferType os)) :
    (p,q,s)∈p3ForkPrefixes c u a b e ↔
      p∈routes c a ∧ q∈routes (follow c p) b ∧ s∈routes (follow u p) e := by
  classical
  simp [p3ForkPrefixes, eq_comm, and_left_comm]

theorem p3_fork_prefixes_card
    (hw : ∀ a∈os.toFinset,Eligible g a)
    (c u : Call R g os L) (hc : Regular (physicalCall c)) (hu : Regular (physicalCall u))
    (M : ℕ) (hM : ∀ e : HostEdge g,((physicalCatalog g os.toFinset hw).offers e).card≤M)
    (a b e : ℕ) (huRoute : ∀ p∈routes c a,p∈routes u a) : (p3ForkPrefixes c u a b e).card≤(2*M)^(a+b+e) := by
  classical
  let d := 2*M
  unfold p3ForkPrefixes
  calc
    _≤∑ p∈routes c a,((routes (follow c p) b).biUnion
      (fun q=>(routes (follow u p) e).image (fun s=>(p,q,s)))).card := card_biUnion_le
    _≤∑ _∈routes c a,d^b*d^e := by
      apply sum_le_sum
      intro p hp
      have hR := degree_regular_on_route (fun T h=>hw T (List.mem_toFinset.mpr h)) c hc a p hp
      have hU := degree_regular_on_route (fun T h=>hw T (List.mem_toFinset.mpr h)) u hu a p (huRoute p hp)
      refine card_biUnion_le.trans ?_
      calc
        _≤∑ _∈routes (follow c p) b,d^e :=
          sum_le_sum fun _ _=>card_image_le.trans (route_count hw _ hU M hM e)
        _=(routes (follow c p) b).card*d^e := by simp
        _≤d^b*d^e := Nat.mul_le_mul_right _ (route_count hw _ hR M hM b)
    _=(routes c a).card*(d^b*d^e) := by simp
    _≤d^a*(d^b*d^e) := Nat.mul_le_mul_right _ (route_count hw _ hc M hM a)
    _=_ := by simp [d,pow_add,mul_assoc]

theorem p3_fork_clipped_prefix
    (c f : Call R g os L) (p q s : List (OfferType os))
    (hp : p∈routes c p.length) (hq : q∈routes (follow c p) q.length)
    (hs : s∈routes (follow f p) s.length) (k : ℕ) :
    let A := min k p.length
    let B := min (k-p.length) q.length
    let C := min (k-p.length-q.length) s.length
    let u := p.take A
    let v := q.take B
    let w := s.take C
    (u,v,w)∈p3ForkPrefixes c f A B C ∧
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
  refine ⟨(p3_mem_fork_prefixes ..).mpr ⟨degree_route_take c p k hp,?_,?_⟩,?_,?_,?_,?_⟩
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
      rw [min_eq_right hk',List.take_append,List.take_of_length_le hk',
        List.take_of_length_le (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
  · rw [List.take_append,List.take_append,List.length_append,Nat.sub_sub]
  · omega

theorem p3_fork_prefixes_actual_card
    (hw : ∀ a∈os.toFinset,Eligible g a)
    (c u : Call R g os L) (hc : Regular (physicalCall c)) (hu : Regular (physicalCall u))
    (M : ℕ) (hM : ∀ e : HostEdge g,((physicalCatalog g os.toFinset hw).offers e).card≤M)
    (a b e : ℕ) (hRoots : c=u ∨ a=0) :
    (p3ForkPrefixes c u a b e).card≤(2*M)^(a+b+e) := by
  apply p3_fork_prefixes_card hw c u hc hu M hM
  intro p hp
  rcases hRoots with he | he
  · simpa only [he] using hp
  · rw [he] at hp ⊢
    simpa [routes] using hp

#print axioms p3_fork_prefixes_actual_card
end
end JSP960.TerminalDegreeAdaptive

