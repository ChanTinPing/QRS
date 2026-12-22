module

public import BookPrivateCavitySameMStaticTrueDegreeGateActualCalendarDirect
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset MeasureTheory JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

theorem degree_gate_gatefirst_sorted (A : List Offer) (S : Finset Offer) (c : Offer→ℝ)
    (hSort : A.Pairwise (fun x y=>c x≤c y)) (hPos : ∀ t∈A,0≤c t) :
    ((A.filter fun t=>decide (t∈S))++(A.filter fun t=>decide (t∉S))).Pairwise
      (fun x y=>(if x∈S then 0 else c x)≤(if y∈S then 0 else c y)) := by
  rw [List.pairwise_append]
  refine ⟨?_,?_,?_⟩
  · apply (hSort.filter _).imp_of_mem
    intro a b ha hb _
    have ha' := of_decide_eq_true (List.mem_filter.mp ha).2
    have hb' := of_decide_eq_true (List.mem_filter.mp hb).2
    simp [ha',hb']
  · apply (hSort.filter _).imp_of_mem
    intro a b ha hb hh
    have ha' := of_decide_eq_true (List.mem_filter.mp ha).2
    have hb' := of_decide_eq_true (List.mem_filter.mp hb).2
    simpa [ha',hb'] using hh
  · intro a ha b hb
    have ha' := of_decide_eq_true (List.mem_filter.mp ha).2
    have hb' := of_decide_eq_true (List.mem_filter.mp hb).2
    simpa [ha',hb'] using hPos b (List.mem_filter.mp hb).1

theorem degree_gate_gatefirst_mem (A : List Offer) (S : Finset Offer) (t : Offer) :
    t∈(A.filter fun q=>decide (q∈S))++(A.filter fun q=>decide (q∉S)) ↔ t∈A := by
  simp only [List.mem_append,List.mem_filter,decide_eq_true_eq]; by_cases ht : t∈S <;> simp [ht]

theorem degree_gate_gatefirst_nodup (A : List Offer) (hA : A.Nodup) (S : Finset Offer) :
    ((A.filter fun t=>decide (t∈S))++(A.filter fun t=>decide (t∉S))).Nodup := by
  rw [List.nodup_append]
  refine ⟨hA.filter _,hA.filter _,?_⟩
  intro x hx y hy hxy
  subst y
  exact (of_decide_eq_true (List.mem_filter.mp hy).2) (of_decide_eq_true (List.mem_filter.mp hx).2)

theorem degree_gate_gatefirst_physical_scan (u v : ℕ) (s0 : Offer) (T : Finset Offer)
    (d : ℕ) (τ : Offer) (S : Finset Offer) (A : List Offer) (c : Offer→ℝ) :
    let G := degreeGateLayers T (degreeGateCoverStart u v s0) d
    ∀ (_ : A.toFinset=G.roster) (_ : A.Nodup)
      (_ : A.Pairwise (fun t q=>c t≤c q))
      (_ : ∀ t∈A,c t∈Set.Ioc 0 1)
      (_ : ∀ t∈A,∀ q∈A,q≠t→c q≠c t)
      (_ : S⊆degreeGateSameType G τ),
    (0,1)∈degreeGateSetScan (fun _=>true) A (degreeGateFiltered G.graph S).toFinset ↔
      (fun t : {t // t∈G.roster} => if t.1∈S then 0 else c t.1)∈
        degreeGateActualClockSurvival u v s0 T d := by
  intro G hA hN hSort hPos hd hS
  let hG := degree_gate_tree_layers T _ (degree_gate_tree_start u v s0) d
  let F := degreeGateCandidateCode G hG
  let B := (A.filter fun t=>decide (t∈S))++(A.filter fun t=>decide (t∉S))
  let C := degreeGateActualClockExtend u v s0 T d (fun t : {t // t∈G.roster}=>if t.1∈S then 0 else c t.1)
  have hB (t : Offer) : t∈B↔t∈A := degree_gate_gatefirst_mem A S t
  have hBR (t : Offer) (ht : t∈B) : t∈G.roster := hA ▸ List.mem_toFinset.mpr ((hB t).mp ht)
  have hClk (t : Offer) (ht : t∈B) : C (F t)=(if t∈S then 0 else c t) :=
    degree_gate_extend_actual u v s0 T d _ ⟨t,hBR t ht⟩
  have hSel (t : Offer) (ht : t∈S) : t∈G.roster ∧ G.physical t=τ := mem_filter.mp (hS ht)
  have hBFin : B.toFinset=G.roster := by
    ext t
    exact (List.mem_toFinset.trans (hB t)).trans (hA ▸ List.mem_toFinset.symm)
  have hD : (A.filter fun t=>decide (t∈S)).Pairwise (fun t q=>Disjoint t.edges.toFinset q.edges.toFinset) := by
    apply (hN.filter _).imp_of_mem
    intro t q ht hq hne
    obtain ⟨h1,h2⟩ := hSel t (of_decide_eq_true (List.mem_filter.mp ht).2)
    obtain ⟨h3,h4⟩ := hSel q (of_decide_eq_true (List.mem_filter.mp hq).2)
    exact degree_gate_same_type_resource_disjoint G h1 h3 hne (h2.trans h4.symm)
  have hPrune := degree_gate_native_pruned_scan G.graph A S
    (fun t ht=>G.live t (hSel t ht).1) hD (by rw [hA]; exact hS.trans (filter_subset _ _))
  have hBOrd := degree_gate_gatefirst_sorted A S c hSort (fun t ht=>(hPos t ht).1.le)
  have hBOrd' : B.Pairwise (fun t q=>C (F t)≤C (F q)) :=
    hBOrd.imp_of_mem (fun ha hb h=>by rw [hClk _ ha,hClk _ hb]; exact h)
  have hBC (t : Offer) (ht : t∈B) : C (F t)∈Set.Icc 0 1 := by
    rw [hClk t ht]
    split_ifs with h
    · exact ⟨le_rfl,by norm_num⟩
    · exact ⟨(hPos t ((hB t).mp ht)).1.le,(hPos t ((hB t).mp ht)).2⟩
  have hBT (t : Offer) (ht : t∈B) (hh : C (F t)=0) : (F t).2=τ := by
    rw [hClk t ht] at hh
    by_cases hSt : t∈S
    · change (degreeGateCandidateCode G hG t).2=τ
      simp [degreeGateCandidateCode,(hSel t hSt).1,degreeGateOfferAddress,(hSel t hSt).2]
    · rw [ite_eq_right hSt] at hh
      exact False.elim ((hPos t ((hB t).mp ht)).1.ne' hh)
  have hBQ (t : Offer) (ht : t∈B) (q : Offer) (hq : q∈B) (hne : q≠t)
      (hP : 0<C (F t)) : C (F q)≠C (F t) := by
    rw [hClk t ht] at hP
    rw [hClk t ht,hClk q hq]
    by_cases hSt : t∈S
    · simp [hSt] at hP
    · by_cases hSq : q∈S
      · simpa [hSt,hSq] using (hPos t ((hB t).mp ht)).1.ne
      · simpa [hSt,hSq] using hd t ((hB t).mp ht) q ((hB q).mp hq) hne
  rw [←hPrune]
  exact degree_gate_actual_chronological_calendar_direct u v s0 T d τ B C hBFin
    (degree_gate_gatefirst_nodup A hN S) hBOrd' hBC hBT hBQ
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
