module

public import TrueFourCycleIndependentOffShortTrueFirstBadSuccessorWidth
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.BookJointSurvival JSP960.BookPrivateCavity
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

/-- Count the actual fixed first-rejection fibre. The middle roster
depends on the enrolled prefix, and the suffix roster depends on its
actual exit. Neither is replaced by a Cartesian product of unrelated
physical histories. -/
theorem off_short_first_reject_prefix_bad_suffix_card
    {G : Graph} {T : Finset Offer}
    (s : OffFreshBackwardState G) (A : Finset (List (OffFreshBackwardMove G T))) (j : ℕ)
    (P : Finset (List (OffFreshBackwardMove G T)))
    (D : List (OffFreshBackwardMove G T)→Finset (OffFreshBackwardMove G T))
    (S : List (OffFreshBackwardMove G T)→OffFreshBackwardMove G T→
      Finset (List (OffFreshBackwardMove G T)))
    (p w q : ℕ)
    (hP : P.card≤p) (hD : ∀ X∈P,(D X).card≤w)
    (hS : ∀ X∈P,∀ m∈D X,(S X m).card≤q)
    (hDecode : ∀ B∈A, offFreshActualBadLabelAt s B j →
      ∀ (_ : ∀ i<j,¬offFreshActualBadLabelAt s B i),
      ∃ h : j<B.length,
        B.take j∈P ∧ B[j]∈D (B.take j) ∧ B.drop (j+1)∈S (B.take j) B[j]) :
    (A.filter (fun B=>offFreshActualBadLabelAt s B j ∧
      ∀ i<j,¬offFreshActualBadLabelAt s B i)).card≤p*w*q := by
  let U := P.biUnion (fun X=>(D X).biUnion (fun m=>(S X m).image (fun Y=>X++m::Y)))
  have hSub : (A.filter (fun B=>offFreshActualBadLabelAt s B j ∧
      ∀ i<j,¬offFreshActualBadLabelAt s B i))⊆U := by
    intro B hB
    obtain ⟨hMem,hBad,hBefore⟩ := Finset.mem_filter.mp hB
    obtain ⟨h, h0,h1,h2⟩ := hDecode B hMem hBad hBefore
    apply Finset.mem_biUnion.mpr
    refine ⟨B.take j,h0,Finset.mem_biUnion.mpr ⟨B[j],h1,Finset.mem_image.mpr ⟨B.drop (j+1),h2,?_⟩⟩⟩
    rw [←List.drop_eq_getElem_cons h,List.take_append_drop]
  refine (Finset.card_le_card hSub).trans ?_
  calc
    U.card ≤ ∑ X∈P,((D X).biUnion (fun m=>(S X m).image (fun Y=>X++m::Y))).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ X∈P, w*q := by
      apply Finset.sum_le_sum
      intro X hX
      calc
        _ ≤ ∑ m∈D X,((S X m).image (fun Y=>X++m::Y)).card := Finset.card_biUnion_le
        _ ≤ ∑ _m∈D X,q := Finset.sum_le_sum fun m hm=>Finset.card_image_le.trans (hS X hX m hm)
        _ ≤ w*q := by simpa using Nat.mul_le_mul_right q (hD X hX)
    _ ≤ p*w*q := by simpa [mul_assoc] using Nat.mul_le_mul_right (w*q) hP

end
end JSP960.TrueFourCycle
