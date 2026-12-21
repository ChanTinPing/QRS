module

public import TrueFourCycleFullLedgerTransfer
@[expose] public section

/-! Each ordinary step of a genuine polarized pivotal ancestry fixes
a real priority and proves the full earlier-candidate failure tests
in both active ledgers. These are deterministic source checks for the
subsequent private two-focus time payment. -/
namespace JSP960.TrueFourCycle
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Eager JSP960.BookSingleSurvival.Visits
noncomputable section

variable {O V : Type*} [LinearOrder V]

structure PairedPriorCut (O V : Type*) where
  key : O
  priority : V
  left : O → V
  right : O → V
  roster : List O
  childDepth : ℕ

def pairedPriorCutValid (children : O → List O) (P : PairedPriorCut O V) : Prop :=
  P.left P.key = P.priority ∧ P.right P.key = P.priority ∧
  ∀ keep : O → Bool,
    ((scanner children (P.childDepth+1) P.priority (P.roster.filter keep)).run P.left).2 = true ∧
    ((scanner children (P.childDepth+1) P.priority (P.roster.filter keep)).run P.right).2 = true

/-- The marked endpoint is not charged as an ordinary two-ledger cut.
Every earlier entry uses exactly the eligible raw layer appropriate
to that world, with the same selected clock in the two worlds. -/
theorem pairedPivotPath_produces_prior_cuts {T : Type*}
    (children : O → List O) (kind : O → T) (target : T)
    (k : ℕ) {left right : O → V} {t : V} {rs path : List O}
    (h : PairedPivotPath children kind target k left right t rs path) :
    ∃ Cs : List (PairedPriorCut O V), Cs.map PairedPriorCut.key = path.dropLast ∧
      ∀ C ∈ Cs, pairedPriorCutValid children C := by
  induction k generalizing left right t rs path with
  | zero => cases h
  | succ k ih =>
    cases path with
    | nil => cases h
    | cons o ps =>
      rcases h with ⟨_,hBefore,_,_,hR,hL,hEnd⟩
      rcases hEnd with ⟨_,rfl⟩ | ⟨_,hAgree,_,hTail⟩
      · exact ⟨[],rfl,by simp⟩
      · obtain ⟨Cs,hCs,hCuts⟩ := ih hTail
        have hNonempty : ps ≠ [] := by
          intro hP
          subst ps
          cases k <;> cases hTail
        let C : PairedPriorCut O V := ⟨o,right o,left,right,rs,k⟩
        refine ⟨C::Cs,?_ ,?_⟩
        · rw [List.map_cons,hCs,List.dropLast_cons_of_ne_nil hNonempty]
        · intro D hD
          rcases List.mem_cons.mp hD with rfl | hD
          · refine ⟨hAgree,rfl,fun keep => ⟨?_,?_⟩⟩
            · apply (scanner_succ_survives_iff _ _ _ _ _).mpr
              intro q hq ht
              have hN := hL q (List.mem_of_mem_filter hq) (ht.trans hBefore)
              exact (congrArg Prod.snd (scannerVisits_replays children left k
                (left q) (children q))).symm ▸ hN
            · apply (scanner_succ_survives_iff _ _ _ _ _).mpr
              intro q hq ht
              have hN := hR q (List.mem_of_mem_filter hq) ht
              exact (congrArg Prod.snd (scannerVisits_replays children right k
                (right q) (children q))).symm ▸ hN
          · exact hCuts _ hD

end
end JSP960.TrueFourCycle

