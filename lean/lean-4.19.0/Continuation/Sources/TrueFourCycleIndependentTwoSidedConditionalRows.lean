module

-- Unverified source: true conditional terminal row cap without a max-edge hypothesis.
public import TrueFourCycleIndependentTwoSidedNaturalOn
public import BookPrivateCavitySameMStaticTrueDegreeNativeBands
public import TerminalDegreeLateEnergyOriginalTransfer
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.GlobalRankLaw
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.CodegreeMomentAssembly JSP960.TerminalDegreeAdaptive
open JSP960.BookPrivateCavity
open Finset Filter
open scoped Classical BigOperators Topology
noncomputable section

def nativeIndependentTerminalDegreeBad (n : ℕ) (g : Graph) : Bool :=
  nativeTerminalDegreeBad n ((0.70:ℝ)*Real.sqrt n) ((0.715:ℝ)*Real.sqrt n) g

def nativeConditionalDegreeBad (n : ℕ) (h : PrefixTrace (lowerCommonSteps n)) : ℝ :=
  let T := physicalCompleteOffers n
  let g := rawProxyHost n h
  prob (suffixLaw T g) (fun w=>nativeIndependentTerminalDegreeBad n (suffixTerminal T g w))

theorem native_conditional_degree_bad_mean (n : ℕ) :
    let T := physicalCompleteOffers n
    let G := physicalCompleteGraph n
    let s := lowerCommonSteps n
    mean (prefixLaw T s G) (nativeConditionalDegreeBad n) =
      prob (t4RankN n) (degreeEnergyNativeWindowBad n) := by
  intro T G s
  let L := fun h : PrefixTrace s=>suffixLaw T (host G h)
  let f := fun (h : PrefixTrace s) (w : SuffixRanks T (host G h))=>
    bit (nativeIndependentTerminalDegreeBad n (suffixTerminal T (host G h) w))
  have hMean := (compound_mean (prefixLaw T s G) L f).symm
  change mean (prefixLaw T s G) (nativeConditionalDegreeBad n)=_
  refine hMean.trans ?_
  exact mixed_terminal_probability_eq_one_rank T s G (completeInitial_nodup n)
    (nativeIndependentTerminalDegreeBad n) (Fintype.equivFin _).symm

theorem native_conditional_degree_bad_nonneg (n : ℕ) (h : PrefixTrace (lowerCommonSteps n)) :
    0≤nativeConditionalDegreeBad n h := by
  unfold nativeConditionalDegreeBad prob
  exact Finset.sum_nonneg (fun w hw=>mul_nonneg ((suffixLaw _ _).weight_nonneg w hw)
    (by unfold bit; split <;> norm_num))

theorem native_independent_on_physical_row (n : ℕ) (h : PrefixTrace (lowerCommonSteps n)) (u : Fin n) :
    (∑ v,nativeIndependentOnMatrix n h 0 u v)=
      mean (suffixLaw (physicalCompleteOffers n) (rawProxyHost n h))
        (fun w=>(degree (suffixTerminal (physicalCompleteOffers n) (rawProxyHost n h) w) u.val:ℝ)) := by
  let T := physicalCompleteOffers n
  let G := physicalCompleteGraph n
  let g := rawProxyHost n h
  let Q := suffixLaw T g
  let K (w : SuffixRanks T g) := suffixTerminal T g w
  have hRead (v : Fin n) : nativeIndependentOnMatrix n h 0 u v=
      mean Q (fun w=>prefixAdjacency (K w) u v) := by
    by_cases hv : u=v
    · subst v
      simp [nativeIndependentOnMatrix,signedCenter,twoSidePhysicalMatrix,prefixAdjacency,mean]
    · rw [native_independent_on_matrix_apply n h 0 u v hv,sub_zero]
      apply Finset.sum_congr rfl
      intro w _
      simp [prefixAdjacency,pind,hv,canonicalEdge,edge,K,Q,g,T]
      split <;> rename_i hEdge <;> simp [hEdge]
  have hK (w : SuffixRanks T g) : ∀ e∈K w,e∈G := by
    intro e he
    exact host_subset G h e (mem_of_mem_scan _ _ he)
  have hV (w : SuffixRanks T g) (e : Edge) (he : e∈K w) : e.1<e.2 ∧ e.2<n := by
    exact (completeInitial_mem n e.1 e.2).mp (hK w e he)
  have hN (w : SuffixRanks T g) : (K w).Nodup :=
    scan_nodup _ _ (host_nodup G (completeInitial_nodup n) h)
  simp_rw [hRead]
  change (∑ v,mean Q (fun w=>prefixAdjacency (K w) u v))=mean Q (fun w=>(degree (K w) u.val:ℝ))
  unfold mean
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun w _=>?_ )
  rw [←Finset.mul_sum,prefixAdjacency_row _ (hN w) (fun e he=>(hV w e he).1)
    (fun e he=>(hV w e he).2) u]

theorem native_independent_on_conditional_row_cap (n : ℕ) (h : PrefixTrace (lowerCommonSteps n))
    (u : Fin n) :
    (∑ v,nativeIndependentOnMatrix n h 0 u v)≤
      (0.715:ℝ)*Real.sqrt n+(n:ℝ)*nativeConditionalDegreeBad n h := by
  rw [native_independent_on_physical_row]
  let T := physicalCompleteOffers n
  let G := physicalCompleteGraph n
  let g := rawProxyHost n h
  let Q := suffixLaw T g
  let K (w : SuffixRanks T g) := suffixTerminal T g w
  let S (w : SuffixRanks T g) := nativeIndependentTerminalDegreeBad n (K w)
  let c := (0.715:ℝ)*Real.sqrt n
  have hC : 0≤c := by unfold c; positivity
  have hAll (w : SuffixRanks T g) : (degree (K w) u.val:ℝ)≤n := by
    have hV (e : Edge) (he : e∈K w) : e.1<e.2 ∧ e.2<n :=
      (completeInitial_mem n e.1 e.2).mp (host_subset G h e (mem_of_mem_scan _ _ he))
    have hN : (K w).Nodup := scan_nodup _ _ (host_nodup G (completeInitial_nodup n) h)
    rw [←prefixAdjacency_row _ hN (fun e he=>(hV e he).1) (fun e he=>(hV e he).2) u]
    calc
      _ ≤ ∑ _ : Fin n,(1:ℝ) := Finset.sum_le_sum (fun v _=>by unfold prefixAdjacency; split <;> norm_num)
      _ = _ := by simp
  have hPt (w : SuffixRanks T g) : (degree (K w) u.val:ℝ)≤c+(n:ℝ)*bit (S w) := by
    by_cases hBad : S w=true
    · rw [hBad]
      simpa only [bit,ite_true,mul_one] using (hAll w).trans (le_add_of_nonneg_left hC)
    · have hNot : ¬(∃ v : Fin n,(degree (K w) v.val:ℝ)≤(0.70:ℝ)*Real.sqrt n ∨
          c≤(degree (K w) v.val:ℝ)) := by
        intro hh
        exact hBad (by unfold S nativeIndependentTerminalDegreeBad nativeTerminalDegreeBad t4ClassicalBit; simp only [decide_eq_true_eq]; exact hh)
      have hu : (degree (K w) u.val:ℝ)<c := lt_of_not_ge (fun hh=>hNot ⟨u,Or.inr hh⟩)
      have hf : S w=false := Bool.eq_false_iff.mpr hBad
      simpa [hf,bit] using hu.le
  change mean Q (fun w=>(degree (K w) u.val:ℝ))≤c+(n:ℝ)*prob Q S
  calc
    _ ≤ mean Q (fun w=>c+(n:ℝ)*bit (S w)) := by
      unfold mean
      exact Finset.sum_le_sum (fun w hw=>mul_le_mul_of_nonneg_left (hPt w) (Q.weight_nonneg w hw))
    _ = _ := by
      unfold mean prob
      simp_rw [mul_add,show ∀ w : SuffixRanks T g,Q.weight w*((n:ℝ)*bit (S w))=
        (n:ℝ)*(Q.weight w*bit (S w)) by intro w; ring]
      rw [Finset.sum_add_distrib,←Finset.sum_mul,←Finset.mul_sum,Q.total,one_mul]

theorem eventually_native_independent_on_conditional_rows :
    ∀ᶠ n : ℕ in atTop,
      let T := physicalCompleteOffers n
      let G := physicalCompleteGraph n
      let P := prefixLaw T (lowerCommonSteps n) G
      prob P (fun h=>decide (∃ u : Fin n,2*Real.sqrt n<∑ v,nativeIndependentOnMatrix n h 0 u v))≤
        2*(n:ℝ)⁻¹ := by
  filter_upwards [degree_energy_native_window_tail 2 (by norm_num),eventually_ge_atTop (1:ℕ)] with n hBound hn
  intro T G P
  have hn' : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hSQ : 1≤Real.sqrt (n:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  refine (Finset.sum_le_sum (fun h hh=>?_)).trans
    ((terminal_late_outcome_markov P (nativeConditionalDegreeBad n) (n:ℝ)⁻¹
      (inv_pos.mpr hn') (fun h _=>native_conditional_degree_bad_nonneg n h)).trans ?_)
  · apply mul_le_mul_of_nonneg_left _ (P.weight_nonneg h hh)
    by_cases hC : (n:ℝ)⁻¹<nativeConditionalDegreeBad n h
    · simp only [hC,decide_true,bit]
      split <;> norm_num
    · have hNo : ¬∃ u : Fin n,2*Real.sqrt n<∑ v,nativeIndependentOnMatrix n h 0 u v := by
        rintro ⟨u,hu⟩
        have hU := native_independent_on_conditional_row_cap n h u
        have hP := mul_le_mul_of_nonneg_left (le_of_not_gt hC) hn'.le
        rw [mul_inv_cancel₀ hn'.ne'] at hP
        linarith only [hU,hP,hSQ,hu]
      simp [hNo,hC,bit]
  · rw [native_conditional_degree_bad_mean n]
    refine (div_le_div_of_nonneg_right hBound (inv_nonneg.mpr hn'.le)).trans_eq ?_
    rw [div_inv_eq_mul,mul_assoc]
    apply congrArg (fun x : ℝ=>2*x)
    calc
      (n:ℝ)^(-(2:ℝ))*(n:ℝ)=(n:ℝ)^(-(2:ℝ))*(n:ℝ)^(1:ℝ) := by rw [Real.rpow_one]
      _ = (n:ℝ)^(-(1:ℝ)) := by rw [←Real.rpow_add hn']; norm_num
      _ = (n:ℝ)⁻¹ := by rw [Real.rpow_neg hn'.le,Real.rpow_one]

#print axioms eventually_native_independent_on_conditional_rows
end
end JSP960.TrueFourCycle
