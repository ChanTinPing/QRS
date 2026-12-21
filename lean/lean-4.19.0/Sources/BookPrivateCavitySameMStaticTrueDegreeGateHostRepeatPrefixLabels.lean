module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostRepeatPrefixTrace
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

theorem degree_gate_repeat_prefix_labels_exact
    (L : List Offer) (F : List ((ℕ×ℕ)×ℕ)) (q : Offer) (φ : ℕ → ℕ)
    (hRecord : ∀ (i : ℕ) (t : Offer), L[i]? = some t →
      ∃ z : (ℕ×ℕ)×ℕ, F[i]? = some z ∧ z.2 = φ t.c) :
    let R := degreeGateBirthAgeIndices L q.c
    let Z := degreeGateRepeatSchedule L.length (L.idxOf q) R
    let J := degreeGateReindexTrace F Z
    (J.take R.card).map Prod.snd =
      (R.sort (· ≤ ·)).map (fun i => φ (L[i]?.getD q).c) := by
  intro R Z J
  have hTake : Z.take R.card = R.sort (· ≤ ·) := by
    change (R.sort (· ≤ ·) ++ _).take R.card = _
    rw [← Finset.length_sort (s:=R) (r:=(· ≤ ·)), List.take_left]
  change ((Z.map fun j => F[j]?.getD ((0,0),0)).take R.card).map Prod.snd = _
  rw [← List.map_take,hTake,List.map_map]
  apply List.map_congr_left
  intro i hi
  have hiL : i < L.length := mem_range.mp (mem_filter.mp ((Finset.mem_sort _).mp hi)).1
  obtain ⟨z,hz,hz'⟩ := hRecord i L[i] (List.getElem?_eq_getElem hiL)
  simp [hz,hz',List.getElem?_eq_getElem hiL]

theorem degree_gate_repeat_prefix_labels_nodup
    (L : List Offer) (F : List ((ℕ×ℕ)×ℕ)) (q : Offer) (φ : ℕ → ℕ)
    (hRecord : ∀ (i : ℕ) (t : Offer), L[i]? = some t →
      ∃ z : (ℕ×ℕ)×ℕ, F[i]? = some z ∧ z.2 = φ t.c)
    (hL : L.Nodup)
    (hInj : ∀ x ∈ L, ∀ y ∈ L, x.c < q.c → y.c < q.c → φ x.c = φ y.c → x=y)
    (hRoot : φ 0 ≠ φ 1)
    (hRootL : ∀ x ∈ L, x.c < q.c → φ x.c ≠ φ 0 ∧ φ x.c ≠ φ 1) :
    let R := degreeGateBirthAgeIndices L q.c
    let Z := degreeGateRepeatSchedule L.length (L.idxOf q) R
    let J := degreeGateReindexTrace F Z
    (φ 0 :: φ 1 :: (J.take R.card).map Prod.snd).Nodup := by
  intro R Z J
  rw [degree_gate_repeat_prefix_labels_exact L F q φ hRecord]
  have hGet (i : ℕ) (hi : i ∈ R.sort (· ≤ ·)) :
      ∃ hiL : i < L.length, (L[i]?.getD q)=L[i] ∧ L[i].c < q.c := by
    have hR : i ∈ R := (Finset.mem_sort _).mp hi
    have hiL := mem_range.mp (mem_filter.mp hR).1
    exact ⟨hiL,by simp [List.getElem?_eq_getElem hiL],
      (degree_gate_birth_age_indexed L q.c i L[i] (List.getElem?_eq_getElem hiL)).mp hR⟩
  simp only [List.nodup_cons,List.mem_cons,not_or]
  refine ⟨⟨hRoot,?_⟩,?_,?_⟩
  · rintro (H : φ 0 ∈ (R.sort (· ≤ ·)).map _)
    obtain ⟨i,hi,hF⟩ := List.mem_map.mp H
    obtain ⟨hiL,hi',hAge⟩ := hGet i hi
    rw [hi'] at hF
    exact (hRootL L[i] (List.getElem_mem hiL) hAge).1 hF
  · rintro (H : φ 1 ∈ (R.sort (· ≤ ·)).map _)
    obtain ⟨i,hi,hF⟩ := List.mem_map.mp H
    obtain ⟨hiL,hi',hAge⟩ := hGet i hi
    rw [hi'] at hF
    exact (hRootL L[i] (List.getElem_mem hiL) hAge).2 hF
  · apply (Finset.sort_nodup _ _).map_on
    intro i hi j hj hEq
    obtain ⟨hiL,hi',hiA⟩ := hGet i hi
    obtain ⟨hjL,hj',hjA⟩ := hGet j hj
    rw [hi',hj'] at hEq
    have H := hInj L[i] (List.getElem_mem hiL) L[j] (List.getElem_mem hjL) hiA hjA hEq
    have hFin : (⟨i,hiL⟩ : Fin L.length) = ⟨j,hjL⟩ := List.nodup_iff_injective_getElem.mp hL H
    exact congrArg Fin.val hFin

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
