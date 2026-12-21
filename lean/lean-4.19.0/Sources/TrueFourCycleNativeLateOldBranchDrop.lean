module

public import TrueFourCycleNativeLateOldWordCard
public import TrueFourCycleNativeUnbranchedWords
@[expose] public section

/-! Deduplicate old requested rows without charging an entire common
ancestry twice. Only the first outgoing gate at a fork of two
marked words is omitted. Its physical offer type costs at most
one place in the bounded gate roster. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open scoped List BigOperators
noncomputable section

def branchTypeSingleton {A : Type*} [DecidableEq A] (w : List A) : Finset A :=
  match w.getLast? with
  | none => ∅
  | some a => {a}

theorem branchTypeSingleton_card {A : Type*} [DecidableEq A] (w : List A) :
    (branchTypeSingleton w).card≤1 := by
  unfold branchTypeSingleton
  split <;> simp

def oldBranchGateTypes {A R K : Type*} [Fintype K] [DecidableEq A]
    (W : K→R×List A) : Finset A :=
  (boundedStemBranchGates W).biUnion (fun p=>branchTypeSingleton p.2)

theorem oldBranchGateTypes_card {A R K : Type*} [Fintype K] [DecidableEq A] (W : K→R×List A) :
    (oldBranchGateTypes W).card≤(Fintype.card K)^2 := by
  calc
    _ ≤ (boundedStemBranchGates W).card*1 :=
      Finset.card_biUnion_le_card_mul _ _ _ (fun p _=>branchTypeSingleton_card p.2)
    _ ≤ _ := by rw [Nat.mul_one]; exact bounded_stem_branch_gates_card W

theorem last_of_exact_prefix {A : Type*} (w : List A) (d : ℕ) (h : d<w.length) :
    (w.take (d+1)).getLast?=w[d]? := by
  rw [List.getLast?_eq_getElem?,List.length_take,min_eq_left (by omega : d+1≤w.length)]
  simp only [Nat.add_sub_cancel]
  exact List.getElem?_take_of_lt (by omega)

theorem nonbranch_distinct_gates_have_distinct_tagged_stems
    {A R K : Type*} [Fintype K] [DecidableEq A] (W : K→R×List A)
    (i j : K) (d e : ℕ) (x y : A)
    (hD : d<(W i).2.length) (hE : e<(W j).2.length)
    (hx : (W i).2[d]?=some x) (hy : (W j).2[e]?=some y)
    (hX : x∉oldBranchGateTypes W) (hDiff : x≠y) :
    wordStem W i d≠wordStem W j e := by
  classical
  intro hStem
  have hSkip : wordStem W i (d+1)∉boundedStemBranchGates W := by
    intro hIn
    apply hX
    apply Finset.mem_biUnion.mpr
    refine ⟨_,hIn,?_⟩
    change x∈branchTypeSingleton ((W i).2.take (d+1))
    simp [branchTypeSingleton,last_of_exact_prefix _ _ hD,hx]
  have hEq := unbranched_retained_gate_identified_by_stem W i j d e hD hE hSkip hStem
  have hV := congrArg (fun p : R×List A=>p.2.getLast?) hEq
  change ((W i).2.take (d+1)).getLast?=((W j).2.take (e+1)).getLast? at hV
  rw [last_of_exact_prefix _ _ hD,last_of_exact_prefix _ _ hE,hx,hy] at hV
  exact hDiff (Option.some.inj hV)

variable {os : List Offer} {m : ℕ} {ban : Finset Offer}
local instance : DecidableEq (OfferType (trimOffers os ban)) := Classical.decEq _

def retainedInteriorRoster {R : Type*} (M : Finset Edge)
    (w : Edge→List (OfferType (trimOffers os ban))) (tag : M→R) :
    Finset (OfferType (trimOffers os ban)) :=
  M.biUnion (fun q=>interiorWordTypes (w q).reverse) \ oldBranchGateTypes (fun q : M=>(tag q,(w q.val).reverse))

set_option maxHeartbeats 1600000 in
theorem retained_interiors_union_has_bounded_root_tip_and_branch_loss {R : Type*}
    (L : BirthLog m) (M : Finset Edge)
    (w : Edge→List (OfferType (trimOffers os ban))) (tag : M→R)
    (hw : ∀ q∈M,RegisteredPortWord L ban q (w q)) :
    let S := retainedInteriorRoster M w tag
    let W := fun q : M=>(tag q,(w q.val).reverse)
    (L.retainedBirths M).card≤S.card+2*M.card+M.card^2 ∧
      (∀ T∈S,∃ q : M,∃ i : ℕ, i + 1 < (W q).2.length ∧ 0 < i ∧ (W q).2[i]?=some T) ∧
      ∀ (T U : OfferType (trimOffers os ban)),T∈S→U∈S→T≠U→
        ∀ (q r : M) (i j : ℕ),i<(W q).2.length→j<(W r).2.length→
          (W q).2[i]?=some T→(W r).2[j]?=some U→wordStem W q i≠wordStem W r j := by
  classical
  intro S W
  let paid := M.biUnion (fun q=>interiorWordTypes (w q).reverse)
  have hS : S=paid \ oldBranchGateTypes W := rfl
  obtain ⟨hB,hOcc⟩ := actual_retained_old_bans_need_at_most_two_unpaid_per_endpoint_word L M w hw
  change (L.retainedBirths M).card≤paid.card+2*M.card at hB
  have hC : (oldBranchGateTypes W).card≤M.card^2 := by
    simpa only [Fintype.card_coe] using oldBranchGateTypes_card W
  have hDiff : paid.card≤S.card+(oldBranchGateTypes W).card := by
    rw [hS]
    exact (Finset.card_sdiff_add_card_inter paid (oldBranchGateTypes W)).ge.trans
      (Nat.add_le_add_left (Finset.card_le_card Finset.inter_subset_right) _)
  refine ⟨by omega,?_,?_⟩
  · intro T hT
    rw [hS] at hT
    obtain ⟨q,hq,i,hi,hpos,hEq⟩ := hOcc T (Finset.mem_sdiff.mp hT).1
    exact ⟨⟨q,hq⟩,i,hi,hpos,hEq⟩
  · intro T U hT _ hTU q r i j hi hj ht hu
    rw [hS] at hT
    exact nonbranch_distinct_gates_have_distinct_tagged_stems W q r i j T U hi hj ht hu
      (Finset.mem_sdiff.mp hT).2 hTU

end
end JSP960.TrueFourCycle
