module

public import TrueFourCycleHigherOffNativePaidBin
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
open JSP960.BookPrivateCavity.SameM Finset
open scoped Classical
noncomputable section

def higherOffCornerMap {n : ℕ} (v : HigherOffTuple n) : Fin 4→ℕ :=
  ![v.1.val,v.2.1.val,v.2.2.1.val,v.2.2.2.val]

theorem higher_off_corners_finite_geometry {n : ℕ} (v : HigherOffTuple n)
    (h : distinctCycle v.1 v.2.1 v.2.2.1 v.2.2.2) :
    ∃ c : Fin 4↪ℕ, Finset.univ.map c=higherOffSeen v ∧
      (∀ i,higherOffPhysicalRim c i=nativeRimEdges v.1 v.2.1 v.2.2.1 v.2.2.2 i) ∧
      Function.Injective (nativeRimEdges v.1 v.2.1 v.2.2.1 v.2.2.2) := by
  obtain ⟨hab,hac,had,hbc,hbd,hcd⟩ := h
  have int (a b : Fin n) (hh : a≠b) : a.val≠b.val :=
    fun he=>hh (Fin.ext he)
  have H₁ := int _ _ hab
  have H₂ := int _ _ hac
  have H₃ := int _ _ had
  have H₄ := int _ _ hbc
  have H₅ := int _ _ hbd
  have H₆ := int _ _ hcd
  let c : Fin 4↪ℕ := ⟨higherOffCornerMap v,by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [higherOffCornerMap,Ne.symm H₁,Ne.symm H₂,
      Ne.symm H₃,Ne.symm H₄,Ne.symm H₅,Ne.symm H₆]⟩
  refine ⟨c,?_,?_,?_⟩
  · ext x
    simp only [Finset.mem_map,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨i,rfl⟩
      fin_cases i <;> simp [c,higherOffCornerMap,higherOffSeen]
    · intro hx
      simp only [higherOffSeen,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with h|h|h|h
      · exact ⟨0,h.symm⟩
      · exact ⟨1,h.symm⟩
      · exact ⟨2,h.symm⟩
      · exact ⟨3,h.symm⟩
  · intro i
    fin_cases i <;> simp [c,higherOffCornerMap,higherOffPhysicalRim,nativeRimEdges,edge_comm]
  · intro i j hh
    fin_cases i <;> fin_cases j <;>
      simp_all [nativeRimEdges,edge_eq_iff,Ne.symm H₁,Ne.symm H₂,Ne.symm H₃,
        Ne.symm H₄,Ne.symm H₅,Ne.symm H₆]

theorem higher_off_native_active_min_card (S : Finset (Fin 4))
    (hS : S∈higherOrOppositeRims) : 2≤S.card := by
  rcases (Finset.mem_filter.mp hS).2 with h|h
  · omega
  · rcases h with rfl|rfl <;> decide

theorem higher_off_native_live_seed_card {n : ℕ} (v : HigherOffTuple n)
    (seed : Finset Edge) (S : Finset (Fin 4))
    (hInjective : Function.Injective (nativeRimEdges v.1 v.2.1 v.2.2.1 v.2.2.2))
    (hLive : S⊆higherOffCellLive v seed) : S.card≤seed.card := by
  let e : Fin 4↪Edge := ⟨_,hInjective⟩
  have hCard : (S.map e).card=S.card := by simp
  rw [←hCard]
  apply Finset.card_le_card
  intro f hf
  obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hf
  exact (Finset.mem_filter.mp (hLive hi)).2

end
end JSP960.TrueFourCycle
