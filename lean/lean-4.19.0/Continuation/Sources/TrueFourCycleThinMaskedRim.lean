module

public import TrueFourCycleThinEndpointList
public import TrueFourCycleThinRimFootprint
public import TrueFourCycleThinSharedCut
public import TrueFourCycleThinFreshRawAdmission
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical List
noncomputable section

/-- Interior labels of an endpoint tape are distinct and outside
the one actual prefix footprint. Repeated prescribed endpoints
are allowed, since both are left out of this list. -/
theorem off_thin_masked_middle_nodup_disjoint
    {I : Type*} (s t : I) (B : Finset I) (Q : List I) :
    let U := (s::Q)++[t]
    (∀ (i j : ℕ) (hi : i<U.length) (hj : j<U.length), i<j →
      ¬(i=0 ∧ j=Q.length+1) → U[i]≠U[j]) →
    (∀ (j : ℕ) (hj : j<U.length), 0<j → j<Q.length+1 → U[j]∉B) →
    Q.Nodup ∧ Disjoint B Q.toFinset := by
  intro U hRepeat hBan
  have hElem (i : ℕ) (hi : i<Q.length) :
      U[i+1]'(by simp [U]; omega)=Q[i] := by
    unfold U
    rw [List.getElem_append_left (show i+1<(s::Q).length by simpa using hi)]
    rfl
  constructor
  · apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hlt
    have hd := hRepeat (i+1) (j+1) (by simp [U]; omega) (by simp [U]; omega)
      (by omega) (by omega)
    rw [hElem i hi,hElem j hj] at hd
    exact hd
  · apply Finset.disjoint_left.mpr
    intro v hv hin
    obtain ⟨i,hi,hv'⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hin)
    have hb := hBan (i+1) (by simp [U]; omega) (by omega) (by omega)
    rw [hElem i hi,hv'] at hb
    exact hb hv

/-- Single aliases split into two nonempty arms meeting at a fresh
interior label, or an empty arm whose endpoint is the one allowed
old meeting. In each case the exact loss is one. -/
theorem off_thin_masked_split_footprint
    (B : Finset ℕ) (s t : ℕ) (Q : List ℕ) (a b : ℕ)
    (hLen : Q.length+1=a+b) (hs : s∈B) (ht : t∈B)
    (hQ : Q.Nodup) (hDisj : Disjoint B Q.toFinset) :
    ∃ L R y, L.length=a ∧ R.length=b ∧
      (s::L).getLast?=some y ∧ (t::R).getLast?=some y ∧
      (B∪L.toFinset∪R.toFinset).card+1=B.card+a+b ∧
      ((s::Q)++[t]) = ((s::L).dropLast ++ (t::R).reverse) := by
  cases a with
  | zero =>
    refine ⟨[],Q.reverse++[s],s,by simp,by simp; omega,by simp,by rw [←List.cons_append,List.getLast?_append]; rfl,?_,?_⟩
    · have h := off_thin_pair_footprint_card_old_meeting B Q.reverse s hs (List.nodup_reverse.mpr hQ)
        (by simpa only [List.toFinset_reverse] using hDisj)
      have hR : (Q.reverse++[s]).length=b := by simp; omega
      rw [hR] at h
      simpa using h
    · simp [List.reverse_append,List.append_assoc]
  | succ a =>
    cases b with
    | zero =>
      refine ⟨Q++[t],[],t,by simp; omega,by simp,by rw [←List.cons_append,List.getLast?_append]; rfl,by simp,?_,?_⟩
      · have h := off_thin_pair_footprint_card_old_meeting B Q t ht hQ hDisj
        have hL : (Q++[t]).length=a+1 := by simp; omega
        rw [hL] at h
        simpa using h
      · have hd : (s::(Q++[t])).dropLast=s::Q := by rw [←List.cons_append,List.dropLast_concat]
        rw [hd]
        simp
    | succ b =>
      let L := Q.take a
      have hL : L.length=a := by
        unfold L
        rw [List.length_take]
        omega
      have hDrop : (Q.drop a).length=b+1 := by
        rw [List.length_drop]
        omega
      cases hh : Q.drop a with
      | nil => simp [hh] at hDrop
      | cons y K =>
        have hQ' : Q=L++y::K := by
          have h := List.take_append_drop a Q
          rw [hh] at h
          exact h.symm
        let R := K.reverse
        have hR : R.length=b := by
          unfold R
          rw [List.length_reverse]
          simp [hh] at hDrop
          exact hDrop
        have hPerm : (L++R++[y]).Perm Q := by
          calc
            _ ~ L++K++[y] := ((List.reverse_perm K).append_left L).append_right [y]
            _ ~ L++([y]++K) := by
              simpa only [List.append_assoc] using
                (List.perm_append_comm (l₁:=K) (l₂:=[y])).append_left L
            _ ~ Q := by rw [hQ']; rfl
        have hDisj' : Disjoint B (L++R++[y]).toFinset := by
          have he : (L++R++[y]).toFinset=Q.toFinset := by
            ext i
            simp only [List.mem_toFinset]
            exact hPerm.mem_iff
          rwa [he]
        refine ⟨L++[y],R++[y],y,by simp [hL],by simp [hR],by rw [←List.cons_append,List.getLast?_append]; rfl,by rw [←List.cons_append,List.getLast?_append]; rfl,?_,?_⟩
        · have h := off_thin_pair_footprint_card_new_meeting B L R y
            (hPerm.nodup_iff.mpr hQ) hDisj'
          simpa only [List.length_append,List.length_cons,List.length_nil,zero_add,hL,hR,
            Nat.succ_eq_add_one,Nat.add_assoc] using h
        · rw [hQ']
          have hd : (s::(L++[y])).dropLast=s::L := by rw [←List.cons_append,List.dropLast_concat]
          rw [hd]
          simp [R,List.reverse_append,List.append_assoc]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
