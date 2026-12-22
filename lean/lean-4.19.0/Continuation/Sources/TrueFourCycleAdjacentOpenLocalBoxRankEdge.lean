module

-- Source only. Ordered endpoint transport of the raw physical edge L1.
public import TrueFourCycleAdjacentOpenLocalBoxGram
public import TrueFourCycleRawProxyNativeComparison
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity JSP960.CodegreeMomentAssembly
open JSP960.BookJointSurvival
open scoped Classical BigOperators
noncomputable section

theorem adjacent_local_centered_symmetric {n : ℕ} (G : Graph) (m : CutEdge G→ℝ)
    (c : ℝ) (i j : Fin n) :
    adjacentLocalCentered G m c i j=adjacentLocalCentered G m c j i := by
  by_cases he : i=j
  · subst j
    rfl
  · have eh : j≠i := Ne.symm he
    have heq := edge_comm i.val j.val
    by_cases hj : edge i.val j.val∈G.toFinset
    · have hi : edge j.val i.val∈G.toFinset := heq ▸ hj
      have hEt : (⟨edge i.val j.val,hj⟩ : CutEdge G)=⟨edge j.val i.val,hi⟩ := Subtype.ext heq
      simp only [adjacentLocalCentered,he,eh,ite_false,dite_eq_left hj,dite_eq_left hi,hEt]
    · have hi : edge j.val i.val∉G.toFinset := heq ▸ hj
      simp only [adjacentLocalCentered,he,eh,ite_false,dite_eq_right hj,dite_eq_right hi]

theorem adjacent_local_centered_dense_l1_le {n : ℕ} (G : Graph) (x y : CutEdge G→ℝ) (c : ℝ) :
    (∑ i : Fin n,∑ j : Fin n,|adjacentLocalCentered G x c i j-adjacentLocalCentered G y c i j|)≤
      2*(∑ e,|x e-y e|) := by
  let F (p : Fin n×Fin n) :=
    |adjacentLocalCentered G x c p.1 p.2-adjacentLocalCentered G y c p.1 p.2|
  let S := (Finset.univ : Finset (Fin n×Fin n)).filter
    (fun p=>p.1<p.2 ∧ edge p.1.val p.2.val∈G.toFinset)
  have hParts (p : Fin n×Fin n) : F p=
      (if p∈S then F p else 0)+(if p.swap∈S then F p else 0) := by
    have hE : edge p.1.val p.2.val=edge p.2.val p.1.val := edge_comm _ _
    unfold S
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Prod.fst_swap,Prod.snd_swap,←hE]
    rcases lt_trichotomy p.1 p.2 with h|h|h
    · by_cases hm : edge p.1.val p.2.val∈G.toFinset
      · simp [h,hm,not_lt_of_ge h.le]
      · simp [F,adjacentLocalCentered,h.ne,hm,show edge p.1.val p.2.val∉G from fun he=>hm (List.mem_toFinset.mpr he)]
    · simp [F,adjacentLocalCentered,h]
    · by_cases hm : edge p.1.val p.2.val∈G.toFinset
      · simp [h,hm,not_lt_of_ge h.le]
      · simp [F,adjacentLocalCentered,h.ne.symm,hm,show edge p.1.val p.2.val∉G from fun he=>hm (List.mem_toFinset.mpr he)]
  have hX (p : Fin n×Fin n) : F p.swap=F p := by
    unfold F
    change |adjacentLocalCentered G x c p.2 p.1-adjacentLocalCentered G y c p.2 p.1|=
      |adjacentLocalCentered G x c p.1 p.2-adjacentLocalCentered G y c p.1 p.2|
    rw [adjacent_local_centered_symmetric G x c p.2 p.1,adjacent_local_centered_symmetric G y c p.2 p.1]
  let Y (p : Fin n×Fin n) := if p∈S then F p else 0
  have hTw : (∑ p : Fin n×Fin n,F p)=2*(∑ p∈S,F p) := by
    calc
      _ = (∑ p : Fin n×Fin n,Y p)+(∑ p : Fin n×Fin n,Y p.swap) := by
        rw [←Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro p _
        rw [hParts p]
        simp only [Y,hX p]
      _ = 2*(∑ p : Fin n×Fin n,Y p) := by
        have h := Equiv.sum_comp (Equiv.prodComm (Fin n) (Fin n)) Y
        change (∑ p : Fin n×Fin n,Y p.swap)=∑ p : Fin n×Fin n,Y p at h
        rw [h,two_mul]
      _ = _ := by
        congr 1
        unfold Y
        rw [←Finset.sum_filter]
        exact Finset.sum_congr (by ext; simp) (fun _ _=>rfl)
  have hMem (p : S) : p.val.1<p.val.2 ∧ edge p.val.1.val p.val.2.val∈G.toFinset := by
    simpa only [S,Finset.mem_filter,Finset.mem_univ,true_and] using p.property
  let E : S ↪ CutEdge G := {
    toFun := fun p=>⟨edge p.val.1.val p.val.2.val,(hMem p).2⟩
    inj' := by
      intro p q h
      have h' := congrArg (fun x : CutEdge G=>x.val) h
      change edge p.val.1.val p.val.2.val=edge q.val.1.val q.val.2.val at h'
      have hp : p.val.1.val≤p.val.2.val := (hMem p).1.le
      have hq : q.val.1.val≤q.val.2.val := (hMem q).1.le
      rw [edge_of_le hp,edge_of_le hq] at h'
      exact Subtype.ext (Prod.ext (Fin.ext (congrArg Prod.fst h')) (Fin.ext (congrArg Prod.snd h'))) }
  let loss (e : CutEdge G) := |x e-y e|
  have hCell (p : S) : F p.val=loss (E p) := by
    have hp := hMem p
    unfold F loss adjacentLocalCentered
    rw [ite_eq_right hp.1.ne,ite_eq_right hp.1.ne,dite_eq_left hp.2,dite_eq_left hp.2,sub_sub_sub_cancel_right]
    rfl
  have hP : (∑ p∈S,F p)≤∑ e : CutEdge G,loss e := by
    calc
      _ = ∑ p∈S.attach,F p.val := (Finset.sum_attach S F).symm
      _ = ∑ p : S,loss (E p) := Finset.sum_congr Finset.attach_eq_univ (fun p _=>hCell p)
      _ = ∑ e∈(Finset.univ : Finset S).map E,loss e := (Finset.sum_map Finset.univ E loss).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun e _ _=>abs_nonneg _)
  have hProd : (∑ p : Fin n×Fin n,F p)=
      ∑ i : Fin n,∑ j : Fin n,|adjacentLocalCentered G x c i j-adjacentLocalCentered G y c i j| := by
    simpa only [Finset.univ_product_univ] using Finset.sum_product Finset.univ Finset.univ F
  rw [←hProd,hTw]
  exact mul_le_mul_of_nonneg_left hP (by norm_num)

/-- The raw marginal vanishes on absent host edges: the exact time-one
law is the finite fresh uniform suffix, which only deletes edges. -/
theorem adjacent_raw_physical_marginal_absent_at_one (T : Finset Offer) (G : Graph)
    (e : Edge) (hE : e∉G) : rawResourceMarginal (liveProposals T G) G e 1=0 := by
  rw [raw_proxy_full_at_one_is_terminal_conditional]
  unfold JSP960.BookSingleSurvival.PrefixMixture.mean
  apply Finset.sum_eq_zero
  intro w _
  have hn : e∉suffixTerminal T G w := by
    intro he
    unfold suffixTerminal terminalGraph at he
    exact hE (mem_of_mem_scan _ _ he)
  simp only [pind,ite_eq_right hn,mul_zero]

/-- The native passive factor and the dense supported extension agree
at every off-diagonal pair on the same accepted forecast. -/
theorem adjacent_raw_passive_uses_local_centered {n : ℕ} (G : Graph) (i j : Fin n) (hij : i≠j) :
    nativeAdjacentTruePassive G i j =
      adjacentLocalCentered G
        (fun e=>rawResourceMarginal (liveProposals (physicalCompleteOffers n) G) G e.val 1)
        (nativePrefixMeanDensity n G) i j := by
  unfold nativeAdjacentTruePassive adjacentLocalCentered
  rw [ite_eq_right hij]
  by_cases he : edge i.val j.val∈G.toFinset
  · rw [dite_eq_left he]
  · rw [dite_eq_right he,adjacent_raw_physical_marginal_absent_at_one _ _ _
      (fun h=>he (List.mem_toFinset.mpr h))]

#print axioms adjacent_local_centered_dense_l1_le
#print axioms adjacent_raw_passive_uses_local_centered
end
end JSP960.TrueFourCycle
