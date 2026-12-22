module

-- Source only. Same-support, same-forecast centered matrix coordinates.
public import BookPrivateCavityHost
public import TrueFourCycleAdjacentOpenLocalBoxAbstract
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookPrivateCavity JSP960.BookJointSurvival
open scoped Classical BigOperators
noncomputable section

def adjacentLocalLiveNbr {n : ℕ} (G : Graph) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun j=>i≠j ∧ edge i.val j.val∈G.toFinset)

def adjacentLocalCentered {n : ℕ} (G : Graph) (m : CutEdge G→ℝ) (c : ℝ)
    (i j : Fin n) : ℝ :=
  if i=j then 0 else (if h : edge i.val j.val∈G.toFinset then m ⟨_,h⟩ else 0)-c

theorem adjacent_local_live_nbr_symm {n : ℕ} (G : Graph) (i j : Fin n) :
    i∈adjacentLocalLiveNbr G j ↔ j∈adjacentLocalLiveNbr G i := by
  simp only [adjacentLocalLiveNbr,Finset.mem_filter,Finset.mem_univ,true_and]
  rw [edge_comm j.val i.val]
  exact and_congr_left' ne_comm

theorem adjacent_local_centered_absolute {n : ℕ} (G : Graph) (m : CutEdge G→ℝ)
    {c lam : ℝ} (hc : 0≤c) (hM : ∀ e,m e∈Set.Icc 0 lam) (i j : Fin n) :
    |adjacentLocalCentered G m c i j|≤c+(if j∈adjacentLocalLiveNbr G i then lam else 0) := by
  by_cases hEq : i=j
  · simpa [adjacentLocalCentered,adjacentLocalLiveNbr,hEq] using hc
  · by_cases he : edge i.val j.val∈G.toFinset
    · have hNb : j∈adjacentLocalLiveNbr G i :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,hEq,he⟩
      simp only [adjacentLocalCentered,ite_eq_right hEq,dite_eq_left he,ite_eq_left hNb]
      have h := hM ⟨edge i.val j.val,he⟩
      exact (abs_sub _ _).trans (by rw [abs_of_nonneg h.1,abs_of_nonneg hc]; linarith only [h.2])
    · have hNb : j∉adjacentLocalLiveNbr G i :=
        fun hh=>he (Finset.mem_filter.mp hh).2.2
      simp only [adjacentLocalCentered,ite_eq_right hEq,dite_eq_right he,ite_eq_right hNb,zero_sub,abs_neg,
        abs_of_nonneg hc,add_zero,le_refl]

theorem adjacent_local_same_center_diff {n : ℕ} (G : Graph)
    (m r : CutEdge G→ℝ) (c eps : ℝ) (h : ∀ e,|m e-r e|≤eps) (i j : Fin n) :
    |adjacentLocalCentered G m c i j-adjacentLocalCentered G r c i j|≤
      if j∈adjacentLocalLiveNbr G i then eps else 0 := by
  by_cases hEq : i=j
  · simp [adjacentLocalCentered,adjacentLocalLiveNbr,hEq]
  · by_cases he : edge i.val j.val∈G.toFinset
    · have hNb : j∈adjacentLocalLiveNbr G i :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,hEq,he⟩
      simpa only [adjacentLocalCentered,ite_eq_right hEq,dite_eq_left he,ite_eq_left hNb,sub_sub_sub_cancel_right] using
        h ⟨edge i.val j.val,he⟩
    · have hNb : j∉adjacentLocalLiveNbr G i :=
        fun hh=>he (Finset.mem_filter.mp hh).2.2
      simp only [adjacentLocalCentered,ite_eq_right hEq,dite_eq_right he,ite_eq_right hNb,sub_self,abs_zero,le_refl]

#print axioms adjacent_local_same_center_diff
end
end JSP960.TrueFourCycle
