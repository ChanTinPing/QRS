module

public import TrueFourCycleSingleChargeTags
@[expose] public section

/-! A merged physical birth chain need not be time ordered in one
array. Split it at monotone changes of the actual source job. Every
within-job payment is ordered, with at most J pieces per physical
chain, not one breakpoint per vertex. -/
namespace JSP960.TrueFourCycle
noncomputable section

variable {X V : Type*} [LinearOrder V]

def labelledClockStep {J : ℕ} (job : X → Fin J) (clock : X → V) (x y : X) : Prop :=
  job x < job y ∨ job x = job y ∧ clock y < clock x

theorem labelledClockStep_trans {J : ℕ} (job : X → Fin J) (clock : X → V) :
    ∀ ⦃a b c⦄, labelledClockStep job clock a b →
      labelledClockStep job clock b c → labelledClockStep job clock a c := by
  rintro a b c (hab | ⟨hab,hx⟩) (hbc | ⟨hbc,hy⟩)
  · exact Or.inl (hab.trans hbc)
  · exact Or.inl (hbc ▸ hab)
  · exact Or.inl (hab.symm ▸ hbc)
  · exact Or.inr ⟨hab.trans hbc,hy.trans hx⟩

def clockJobPiece {J : ℕ} (job : X → Fin J) (p : List X) (j : Fin J) : List X :=
  p.filter (fun x => decide (job x = j))

theorem actual_job_split_strict_order {J : ℕ} (job : X → Fin J)
    (clock : X → V) (p : List X)
    (h : p.IsChain (labelledClockStep job clock)) :
    ∀ j, (clockJobPiece job p j).Pairwise (fun a b => clock b < clock a) := by
  let : IsTrans X (labelledClockStep job clock) := ⟨fun _ _ _ h₁ h₂ => labelledClockStep_trans job clock h₁ h₂⟩
  have hBig := List.isChain_iff_pairwise.mp h
  intro j
  have hSmall := hBig.sublist (List.filter_sublist (l:=p) (p:=fun x => decide (job x = j)))
  apply hSmall.imp_of_mem
  intro a b ha hb he
  have hA : job a = j := of_decide_eq_true (List.mem_filter.mp ha).2
  have hB : job b = j := of_decide_eq_true (List.mem_filter.mp hb).2
  rcases he with hStrict | ⟨_,hCl⟩
  · rw [hA,hB] at hStrict
    exact (lt_irrefl j hStrict).elim
  · exact hCl

theorem true_birth_chain_mixed_clock_split {J : ℕ} (job : X → Fin J) (clock : X → V)
    (p : List X)
    (hJobs : p.IsChain (fun a b => job a ≤ job b))
    (hLocal : p.IsChain (fun a b => job a = job b → clock b < clock a)) :
    ∀ j, (clockJobPiece job p j).Pairwise (fun a b => clock b < clock a) := by
  apply actual_job_split_strict_order
  apply List.isChain_iff_getElem.mpr
  intro i hi
  have hJ := List.isChain_iff_getElem.mp hJobs i hi
  have hC := List.isChain_iff_getElem.mp hLocal i hi
  rcases lt_or_eq_of_le hJ with hlt | heq
  · exact Or.inl hlt
  · exact Or.inr ⟨heq,hC heq⟩

end
end JSP960.TrueFourCycle

