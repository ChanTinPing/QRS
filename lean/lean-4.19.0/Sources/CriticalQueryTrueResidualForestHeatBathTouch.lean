module

public import CriticalQueryTrueResidualForestGraphicTV
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset
open scoped Classical
set_option maxHeartbeats 1000000
noncomputable section
variable {E : Type*} [Fintype E] [DecidableEq E]

/-- Any set of switched configurations can be charged by the set of
candidate edge labels that could generate them. Births carry rate p;
deaths carry rate 1-p. This bound does not need all births to be feasible. -/
theorem forest_heatbath_touched_rate
    (F : Finset E→Prop) (p : ℝ) (hp : 0≤p) (hp1 : p≤1)
    (x : FeasibleEdgeState E F) (wanted : FeasibleEdgeState E F→Prop)
    (A B : Finset E)
    (hA : ∀ (y : FeasibleEdgeState E F) e,e∉x.val→y.val=insert e x.val→wanted y→e∈A)
    (hB : ∀ (y : FeasibleEdgeState E F) e,e∈x.val→y.val=x.val.erase e→wanted y→e∈B) :
    (∑ y,if wanted y then edgeHeatBathRate p x.val y.val else 0)≤
      p*(A.card:ℝ)+(1-p)*(B.card:ℝ) := by
  classical
  let K := fun (y : FeasibleEdgeState E F)=>
    (∑ e∈A,if e∉x.val ∧ y.val=insert e x.val then p else 0)+
    (∑ e∈B,if e∈x.val ∧ y.val=x.val.erase e then 1-p else 0)
  have hP : ∀ y,0≤K y := fun y=>add_nonneg (sum_nonneg fun _ _=>by split_ifs <;> positivity)
    (sum_nonneg fun _ _=>by split_ifs <;> linarith)
  have hK (y : FeasibleEdgeState E F) :
      (if wanted y then edgeHeatBathRate p x.val y.val else 0)≤K y := by
    by_cases hy : wanted y
    · rw [ite_eq_left hy]
      unfold edgeHeatBathRate
      split_ifs with hb hd
      · obtain ⟨e,he,hr⟩ := hb
        have hel := hA y e he hr hy
        apply le_add_of_le_of_nonneg _ (sum_nonneg fun _ _=>by split_ifs <;> linarith)
        have he2 := single_le_sum (f:=fun i=>if i∉x.val ∧ y.val=insert i x.val then p else 0)
          (fun _ _=>ite_nonneg hp le_rfl) hel
        simp only [ite_eq_left (show e∉x.val ∧ y.val=insert e x.val from ⟨he,hr⟩)] at he2
        exact he2
      · obtain ⟨e,he,hr⟩ := hd
        have hex : e∈x.val := by rw [hr]; simp
        have hey : y.val=x.val.erase e := by rw [hr,erase_insert he]
        have hel := hB y e hex hey hy
        apply le_add_of_nonneg_of_le (sum_nonneg fun _ _=>by split_ifs <;> positivity)
        have he2 := single_le_sum (f:=fun i=>if i∈x.val ∧ y.val=x.val.erase i then 1-p else 0)
          (fun _ _=>ite_nonneg (sub_nonneg.mpr hp1) le_rfl) hel
        simp only [ite_eq_left (show e∈x.val ∧ y.val=x.val.erase e from ⟨hex,hey⟩)] at he2
        exact he2
      · exact hP y
    · rw [ite_eq_right hy]
      exact hP y
  have hsum : (∑ y,if wanted y then edgeHeatBathRate p x.val y.val else 0) ≤ ∑ y,K y :=
    sum_le_sum (fun y _=>hK y)
  apply hsum.trans
  simp only [K,sum_add_distrib]
  rw [sum_comm (s:=univ) (t:=A),sum_comm (s:=univ) (t:=B)]
  have hI (S : Finset E) (Q : Prop) [Decidable Q] (u : ℝ) (hu : 0≤u) :
      (∑ y : FeasibleEdgeState E F,if Q ∧ y.val=S then u else 0)≤u := by
    by_cases h : ∃ y : FeasibleEdgeState E F,Q ∧ y.val=S
    · obtain ⟨y,hy⟩ := h
      rw [sum_eq_single y,ite_eq_left hy]
      · intro z _ hz
        exact ite_eq_right (fun hz'=>hz (Subtype.ext (hz'.2.trans hy.2.symm)))
      · simp
    · have hZ (y : FeasibleEdgeState E F) : ¬(Q ∧ y.val=S) := fun h'=>h ⟨y,h'⟩
      simpa [hZ] using hu
  have hAB :
      (∑ e∈A,∑ y : FeasibleEdgeState E F,if e∉x.val ∧ y.val=insert e x.val then p else 0) ≤ (∑ _∈A,p) := by
    apply sum_le_sum
    intro e _
    exact hI (insert e x.val) (e∉x.val) p hp
  have hBB :
      (∑ e∈B,∑ y : FeasibleEdgeState E F,if e∈x.val ∧ y.val=x.val.erase e then 1-p else 0) ≤ (∑ _∈B,(1-p)) := by
    apply sum_le_sum
    intro e _
    exact hI (x.val.erase e) (e∈x.val) (1-p) (sub_nonneg.mpr hp1)
  exact (add_le_add hAB hBB).trans_eq (by simp only [sum_const,nsmul_eq_mul]; ring)

end
end JSP960.CriticalQuery.Predictable

