module

public import BookPrivateCavitySameMStaticCombinedForest
public import BookPrivateCavitySameMStaticForestPinEvent
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open Reservoir
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def frozenMarkedCover (F : Finset (Sym2 V)) (s K : ℕ) (uv : Bool)
    (d parity : ℕ) (X : RowState V) : Finset (Fin s→V×V) := by
  classical
  exact (combinedForestRoster F s K).biUnion fun P=>
    if X∈cappedPinnedRows F uv d parity (forestPins P.1 P.2.2.1 P.2.2.2) then
      pairedMarks (forestTouched P.1 P.2.2.1) s else ∅

theorem frozenMarkedCover_card_le_forest_sum
    (F : Finset (Sym2 V)) (s K : ℕ) (uv : Bool) (d parity : ℕ) (X : RowState V) :
    (frozenMarkedCover F s K uv d parity X).card ≤
      ∑ P∈combinedForestRoster F s K,
        if X∈cappedPinnedRows F uv d parity (forestPins P.1 P.2.2.1 P.2.2.2)
          then (forestTouched P.1 P.2.2.1).card^(2*s) else 0 := by
  classical
  unfold frozenMarkedCover
  exact Finset.card_biUnion_le.trans_eq (Finset.sum_congr rfl (fun P _=>by
    split <;> simp [pairedMarks_card]))

theorem retained_forest_covered_marks
    (F : Finset (Sym2 V)) (s K : ℕ) (uv : Bool) (d parity : ℕ)
    (X : RowState V) (hX : X∈cappedRowStates F uv d parity)
    (hLoop : ∀ x,Sym2.mk.uncurry (x,x)∉F) (f : Fin s→V×V)
    (S : Finset V) (ks : List ℕ) (ps : List (List V))
    (hS : S.card≤s) (hL : ks.length=2*s) (hK : ks.sum≤K)
    (hP : ps∈forestAttachmentRoster (frozenNeighborhood F) ks S)
    (hTip : ∀ x∈forestTouched S ps,rowExclusive X x)
    (hCover : ∀ i,(f i).1∈forestTouched S ps ∧ (f i).2∈forestTouched S ps) :
    f∈frozenMarkedCover F s K uv d parity X := by
  classical
  obtain ⟨c,hc,hPin⟩ := actual_forest_to_alternating_pin F uv d parity S ps X hX hTip hLoop
  unfold frozenMarkedCover
  apply Finset.mem_biUnion.mpr
  refine ⟨(S,ks,ps,c),(mem_combinedForestRoster F s K S ks ps c).mpr ⟨hS,hL,hK,hP,hc⟩,?_⟩
  simp only [ite_eq_left hPin,pairedMarks,Finset.mem_filter,Finset.mem_univ,true_and]
  exact hCover

end JSP960.BookPrivateCavity.SameM
