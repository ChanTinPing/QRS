module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostForkPlan
public import Mathlib.Data.Finset.Sort
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset
open scoped Classical
noncomputable section

def degreeGateRepeatSchedule (n q : ℕ) (F : Finset ℕ) : List ℕ :=
  F.sort (·≤·) ++ ([q] ++ ((Finset.range n) \ insert q F).sort (·≤·))

theorem degree_gate_repeat_schedule_prefix (n q : ℕ) (F : Finset ℕ) :
    (degreeGateRepeatSchedule n q F).take F.card = F.sort (·≤·) := by
  unfold degreeGateRepeatSchedule
  simp

theorem degree_gate_repeat_schedule_chronological (n q : ℕ) (F : Finset ℕ)
    (hq : q∉F)
    (P : ℕ → Option (ℕ×Bool))
    (hO : ∀ i j b, P i=some (j,b) → j < i)
    (hA : ∀ i∈F,∀ j b,P i=some (j,b)→j∈F)
    (hQ : ∀ j b,P q=some (j,b)→j∈F) :
    ∀ i<n,∀ j b,P i=some (j,b) →
      (degreeGateRepeatSchedule n q F).idxOf j < (degreeGateRepeatSchedule n q F).idxOf i := by
  let A := F.sort (·≤·)
  let D := (Finset.range n) \ insert q F
  let B := D.sort (·≤·)
  let Z := degreeGateRepeatSchedule n q F
  have hSorted (S : Finset ℕ) (a b : ℕ) (ha : a∈S) (hb : b∈S) (hab : a<b) :
      (S.sort (·≤·)).idxOf a < (S.sort (·≤·)).idxOf b := by
    let L := S.sort (·≤·)
    have ha' : a∈L := (mem_sort (·≤·)).mpr ha
    have hb' : b∈L := (mem_sort (·≤·)).mpr hb
    have hA' : L.idxOf a<L.length := List.idxOf_lt_length_iff.mpr ha'
    have hB' : L.idxOf b<L.length := List.idxOf_lt_length_iff.mpr hb'
    have hOrder := sort_sorted (r:=(·≤·)) S
    have hlt (hr : L.idxOf b < L.idxOf a) : False := by
      have H := hOrder.rel_get_of_lt (a:=⟨L.idxOf b,hB'⟩) (b:=⟨L.idxOf a,hA'⟩) hr
      change L[L.idxOf b]≤L[L.idxOf a] at H
      rw [List.getElem_idxOf,List.getElem_idxOf] at H
      omega
    have hne : L.idxOf b ≠ L.idxOf a := fun H => hab.ne ((List.idxOf_inj ha' hb').mp H.symm)
    change L.idxOf a<L.idxOf b
    exact lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne)
  have hLeft (i : ℕ) (hi : i∈F) : Z.idxOf i=A.idxOf i :=
    List.idxOf_append_of_mem ((mem_sort (·≤·)).mpr hi)
  have hRight (i : ℕ) (hi : i∉F) (hne : i≠q) :
      Z.idxOf i = A.length+1+B.idxOf i := by
    dsimp [Z,degreeGateRepeatSchedule,A,B,D]
    rw [List.idxOf_append_of_not_mem (by simpa using hi),List.idxOf_cons_ne _ (Ne.symm hne)]
    simp [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  have hMid : Z.idxOf q=A.length := by
    dsimp [Z,degreeGateRepeatSchedule,A,B,D]
    rw [List.idxOf_append_of_not_mem (by simpa using hq),List.idxOf_cons_self]
    simp
  intro i hi j b hp
  have hj := hO i j b hp
  by_cases hiF : i∈F
  · rw [hLeft i hiF,hLeft j (hA i hiF j b hp)]
    exact hSorted F j i (hA i hiF j b hp) hiF hj
  · by_cases hIq : i=q
    · subst i
      have hjF := hQ j b hp
      rw [hMid,hLeft j hjF]
      exact List.idxOf_lt_length_iff.mpr ((mem_sort (·≤·)).mpr hjF)
    · rw [hRight i hiF hIq]
      by_cases hjF : j∈F
      · rw [hLeft j hjF]
        have h : A.idxOf j<A.length := List.idxOf_lt_length_iff.mpr ((mem_sort (·≤·)).mpr hjF)
        omega
      · by_cases hjq : j=q
        · subst j
          rw [hMid]
          omega
        · rw [hRight j hjF hjq]
          have hID : i∈D := mem_sdiff.mpr ⟨mem_range.mpr hi, by simp [hIq,hiF]⟩
          have hJD : j∈D := mem_sdiff.mpr ⟨mem_range.mpr (hj.trans hi), by simp [hjq,hjF]⟩
          exact Nat.add_lt_add_left (hSorted D j i hJD hID hj) _

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
