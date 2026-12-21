module

-- Source-only: true passive row at the actual accepted prefix, before any private approximation.
public import TrueFourCycleAdjacentOpenCompareLedger
public import TrueFourCycleAdjacentTruePassiveBudget
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM JSP960.CodegreeMomentAssembly
open scoped BigOperators Classical
noncomputable section

theorem native_adjacent_raw_passive_supported {n : ℕ} (G : Graph) (hG : Canonical G)
    (u v : Fin n) :
    let L := rawResourceMarginal (liveProposals (physicalCompleteOffers n) G) G (edge u.val v.val) 1
    0≤L ∧ L≤prefixAdjacency G u v := by
  intro L
  let T := physicalCompleteOffers n
  let e := edge u.val v.val
  have hRaw : L=mean (suffixLaw T G) (fun w=>pind (e∈suffixTerminal T G w)) :=
    raw_proxy_full_at_one_is_terminal_conditional T G e
  rw [hRaw]
  let A := prefixAdjacency G u v
  have hP (w : SuffixRanks T G) : 0≤pind (e∈suffixTerminal T G w) ∧
      pind (e∈suffixTerminal T G w)≤A := by
    unfold A
    rw [prefix_adjacent_host_edge_indicator G hG]
    by_cases h : e∈suffixTerminal T G w
    · have he : e∈G := mem_of_mem_scan _ _ h
      simp [e,pind,h,he]
    · by_cases he : e∈G <;> simp [pind,h,he,e]
  constructor
  · unfold mean
    exact Finset.sum_nonneg (fun w hw=>
      mul_nonneg ((suffixLaw T G).weight_nonneg w hw) (hP w).1)
  · calc
      _ ≤ mean (suffixLaw T G) (fun _=>A) := by
        unfold mean
        exact Finset.sum_le_sum (fun w hw=>
          mul_le_mul_of_nonneg_left (hP w).2 ((suffixLaw T G).weight_nonneg w hw))
      _ = _ := by rw [mean,←Finset.sum_mul,(suffixLaw T G).total,one_mul]

theorem native_adjacent_true_passive_row_bound {n : ℕ} (hn : 1≤n) (G : Graph)
    (hG : Canonical G) (hGeom : NativeTerminalC4Geometry n G)
    (hb : 0≤nativePrefixMeanDensity n G ∧ nativePrefixMeanDensity n G≤(n:ℝ)^(-49/100:ℝ))
    (a c : Fin n) (ha : a≠c) :
    (∑ d,|nativeAdjacentTruePassive G c d*nativeAdjacentTruePassive G d a|)≤
      4*(n:ℝ)^(1/50:ℝ) := by
  let N := (n:ℝ)
  let A := prefixAdjacency (N:=n) G
  let L (i j : Fin n) :=
    rawResourceMarginal (liveProposals (physicalCompleteOffers n) G) G (edge i.val j.val) 1
  let b := nativePrefixMeanDensity n G
  have hN : 1≤N := by change (1:ℝ)≤(n:ℝ); exact_mod_cast hn
  have hN0 : 0<N := by linarith
  have hA (i j : Fin n) : 0≤A i j := by
    change 0≤prefixAdjacency G i j
    rw [prefix_adjacent_host_edge_indicator G hG i j]
    split <;> norm_num
  have hL0 (i j : Fin n) : 0≤L i j := (native_adjacent_raw_passive_supported G hG i j).1
  have hL1 (i j : Fin n) : L i j≤A i j := (native_adjacent_raw_passive_supported G hG i j).2
  have hMask (i j : Fin n) : A i j=edgeWeight (terminalEdgeMask (c4PhaseHost n G)) i j := by
    change prefixAdjacency G i j=_
    rw [prefix_adjacent_host_edge_indicator G hG, native_c4_mask_eq_sorted n G hG]
    by_cases h : edge i.val j.val∈G <;> simp [edgeWeight,finiteTerminalGraphBool,h]
  have hDeg (i : Fin n) : (∑ d,A i d)≤N^(101/200:ℝ) := by
    simp_rw [hMask]
    exact hGeom.degree i
  have hCol (j : Fin n) : (∑ d,A d j)≤N^(101/200:ℝ) := by
    simpa only [A,prefixAdjacency_symm G j _] using hDeg j
  have hPair : (∑ d,A c d*A d a)≤N^(1/200:ℝ) := by
    simp_rw [hMask]
    exact hGeom.codegree c a ha.symm
  have hB : |b|≤N^(-49/100:ℝ) := by rw [abs_of_nonneg hb.1]; exact hb.2
  have hMid : |b| * ((∑ d,A c d)+(∑ d,A d a))≤2*N^(3/200:ℝ) := by
    have hCmp := mul_le_mul hB (add_le_add (hDeg c) (hCol a))
      (add_nonneg (Finset.sum_nonneg fun _ _=>hA _ _) (Finset.sum_nonneg fun _ _=>hA _ _)) (by positivity)
    refine hCmp.trans_eq ?_
    rw [←two_mul,mul_left_comm,←Real.rpow_add hN0]
    norm_num
  have hLast : N*|b|^2≤N^(1/50:ℝ) := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg b) hB 2) hN0.le).trans_eq ?_
    calc
      N*(N^(-49/100:ℝ))^2=N^(1:ℝ)*N^((-49/100:ℝ)*(2:ℕ)) := by
        rw [Real.rpow_one,Real.rpow_mul_natCast hN0.le]
      _=_ := by rw [←Real.rpow_add hN0]; norm_num
  have hSmall : N^(1/200:ℝ)≤N^(1/50:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
  have hSmall' : N^(3/200:ℝ)≤N^(1/50:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
  have h := true_adjacent_passive_absolute_row A L b a c hA hL0 hL1
  simp only [Fintype.card_fin] at h
  change (∑ d,|(L c d-b)*(L d a-b)|)≤4*N^(1/50:ℝ)
  refine h.trans ?_
  linarith only [hPair,hMid,hLast,hSmall,hSmall']

#print axioms native_adjacent_true_passive_row_bound
end
end JSP960.TrueFourCycle
