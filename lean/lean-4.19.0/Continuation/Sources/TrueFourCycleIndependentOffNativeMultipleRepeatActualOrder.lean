module

public import TrueFourCycleIndependentOffNativeMultipleRepeatLiteralCompletion
public import BookPrivateCavitySameMStaticTrueDegreeGateHostRepeatSchedule
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

/-- In the actual first-repeat schedule, moving only the paid
prefix and first repeat earlier cannot move a later pin before
one of its already occurring labels. -/
theorem off_native_repeat_schedule_later_anchor_earlier
    (n first i j : ℕ) (pre : Finset ℕ) (hFirst : first∉pre)
    (hi : i<n) (hFree : i∉pre) (hLater : i≠first) (hj : j< i) :
    (degreeGateRepeatSchedule n first pre).idxOf j<
      (degreeGateRepeatSchedule n first pre).idxOf i := by
  let P (r : ℕ) : Option (ℕ×Bool) := if r=i then some (j,true) else none
  have hOnly (r u : ℕ) (b : Bool) (h : P r=some (u,b)) : r=i ∧ u=j := by
    by_cases he : r=i
    · subst r
      simp [P] at h
      exact ⟨rfl,h.1.symm⟩
    · simp [P,he] at h
  have hOrder : ∀ r u b,P r=some (u,b)→u<r := by
    intro r u b h
    obtain ⟨rfl,rfl⟩ := hOnly r u b h
    exact hj
  have hPre : ∀ r∈pre,∀ u b,P r=some (u,b)→u∈pre := by
    intro r hr u b h
    obtain ⟨rfl,_⟩ := hOnly r u b h
    exact (hFree hr).elim
  have hMarked : ∀ u b,P first=some (u,b)→u∈pre := by
    intro u b h
    exact (hLater (hOnly first u b h).1.symm).elim
  exact degree_gate_repeat_schedule_chronological n first pre hFirst P hOrder hPre hMarked
    i hi j true (by simp [P])

/-- Honest later repeat in the raw chronology yields membership
of its pinned label in the *filled* word of the actual reindexer.
Earlier labels may themselves have been repeated. -/
theorem off_native_repeat_schedule_later_label_filled
    (F : List (Edge×ℕ)) (first i j : ℕ) (pre : Finset ℕ)
    (hFirst : first<F.length) (hNot : first∉pre) (hPre : pre⊆range F.length)
    (hi : i<F.length) (hFree : i∉pre) (hLater : i≠first) (hj : j< i)
    (hEq : F[i].2=F[j].2) :
    let Z := degreeGateRepeatSchedule F.length first pre
    let V := (degreeGateReindexTrace F Z).map Prod.snd
    F[i].2∈(V.take (Z.idxOf i)).toFinset := by
  intro Z V
  have hjF : j<F.length := hj.trans hi
  have hI : i∈Z := (degree_gate_repeat_schedule_mem _ _ _ hFirst hPre i).mpr hi
  have hJ : j∈Z := (degree_gate_repeat_schedule_mem _ _ _ hFirst hPre j).mpr hjF
  have hOrd := off_native_repeat_schedule_later_anchor_earlier F.length first i j pre hNot hi hFree hLater hj
  have hJLen : Z.idxOf j<Z.length := List.idxOf_lt_length_iff.mpr hJ
  have hVlen : V.length=Z.length := by simp [V,degreeGateReindexTrace]
  have hIx : Z.idxOf j<(V.take (Z.idxOf i)).length := by
    rw [List.length_take,Nat.lt_min,hVlen]
    exact ⟨hOrd,hJLen⟩
  apply List.mem_toFinset.mpr
  have ht := List.getElem_mem hIx
  rw [List.getElem_take] at ht
  have hValue : V[Z.idxOf j]'(by rw [hVlen]; exact hJLen)=F[j].2 := by
    simp [V,degreeGateReindexTrace,List.getElem_idxOf,List.getElem?_eq_getElem hjF]
  rw [hValue,←hEq] at ht
  exact ht

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
