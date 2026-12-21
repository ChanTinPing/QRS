module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostChartChronology
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

def degreeGateBirthAgeIndices (L : List Offer) (t : ℕ) : Finset ℕ :=
  (Finset.range L.length).filter fun i =>
    ((L[i]?).map Offer.c).getD t<t

theorem degree_gate_birth_age_exact_cut {L : List Offer} (hN : L.Nodup) (t q : ℕ)
    (hQ : q≤L.length) (hCut : L.filter (fun a=>decide (a.c<t))=L.take q) (i : Fin L.length) :
    L[i.val].c<t ↔ i.val<q := by
  constructor
  · intro h
    have hMf : L[i.val]∈L.filter (fun a=>decide (a.c<t)) := List.mem_filter.mpr
      ⟨List.getElem_mem i.isLt,decide_eq_true_eq.mpr h⟩
    rw [hCut] at hMf
    obtain ⟨j,hj⟩ := List.getElem?_of_mem hMf
    have hjQ : j<q := ((List.getElem?_eq_some_iff.mp hj).choose).trans_le (by simp)
    rw [List.getElem?_take_of_lt hjQ] at hj
    obtain ⟨hjL,hJ⟩ := List.getElem?_eq_some_iff.mp hj
    have hE : (⟨j,hjL⟩ : Fin L.length)=i := (List.nodup_iff_injective_getElem.mp hN) hJ
    have hV := congrArg (fun z : Fin L.length=>z.val) hE
    change j=i.val at hV
    exact hV ▸ hjQ
  · intro h
    have hJ : i.val<(L.take q).length := by simp [Nat.min_eq_left hQ,h]
    have hM : L[i.val]∈L.take q := by simpa only [List.getElem_take] using List.getElem_mem hJ
    rw [←hCut] at hM
    exact decide_eq_true_eq.mp (List.mem_filter.mp hM).2

theorem degree_gate_birth_age_indices_merge (A B : List Offer) (s l r k : ℕ)
    (hA : A.Nodup) (hB : B.Nodup) (_hkA : k≤A.length) (hkB : k≤B.length)
    (hl : l≤A.length) (hr : r≤B.length)
    (hLA : A.filter (fun b=>decide (b.c<s))=A.take l)
    (hRB : B.filter (fun b=>decide (b.c<s))=B.take r) :
    degreeGateBirthAgeIndices (A++B.drop k) s =
      Finset.range l ∪ (Finset.range (r-k)).image (fun i=>A.length+i) := by
  ext i
  simp only [degreeGateBirthAgeIndices,mem_union,mem_filter,mem_range,mem_image]
  by_cases hi : i<A.length
  · rw [List.getElem?_append_left hi,List.getElem?_eq_getElem hi]
    have hAge := degree_gate_birth_age_exact_cut hA s l hl hLA ⟨i,hi⟩
    have hI : i<(A++B.drop k).length := by simp; omega
    change i<(A++B.drop k).length ∧ A[i].c<s ↔
      i<l ∨ ∃ a<r-k, A.length+a=i
    rw [and_iff_right_of_imp (fun _=>hI),hAge]
    constructor
    · exact Or.inl
    · rintro (h|⟨a,_,h⟩)
      · exact h
      · omega
  · have hA' : A.length ≤ i := le_of_not_gt hi
    rw [List.getElem?_append_right hA',List.getElem?_drop]
    by_cases h : k+(i-A.length)<B.length
    · rw [List.getElem?_eq_getElem h]
      have hAge := degree_gate_birth_age_exact_cut hB s r hr hRB ⟨k+(i-A.length),h⟩
      change B[k+(i-A.length)].c<s ↔ k+(i-A.length)<r at hAge
      have hI : i<(A++B.drop k).length := by simp; omega
      change i<(A++B.drop k).length ∧ B[k+(i-A.length)].c<s ↔
        i<l ∨ ∃ a<r-k,A.length+a=i
      rw [and_iff_right_of_imp (fun _=>hI),hAge]
      constructor
      · intro hA
        exact Or.inr ⟨i-A.length,by omega,by omega⟩
      · rintro (hA|⟨a,ha,hei⟩)
        · omega
        · omega
    · rw [List.getElem?_eq_none (by omega)]
      change (i<(A++B.drop k).length ∧ s<s) ↔ (i<l ∨ ∃ a<r-k,A.length+a=i)
      constructor
      · intro h
        exact False.elim ((Nat.lt_irrefl _ ) h.2)
      · rintro (hu|⟨a,ha,hei⟩) <;> omega

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
