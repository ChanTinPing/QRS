module

-- UNVERIFIED recovery draft: awaiting sole-compiler replay.
public import TrueFourCycleAdjacentPhysicalRank
public import TrueFourCycleOpenWedgeCanonicalCovariance
@[expose] public section

/-! Literal match between the two-root source of the natural
four-cycle and the open-wedge true query. The match is on one and
the same accepted prefix, with its actual three fixed live ranks. -/
namespace JSP960.TrueFourCycle
open JSP960.BookPrivateCavity.SameM
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open JSP960.CodegreeMomentAssembly
open scoped BigOperators
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

def suffixPairCov {W : Type*} (Q : OutcomeLaw W) (f g : W→ℝ) : ℝ :=
  mean Q (fun r=>f r*g r)-mean Q f*mean Q g

theorem centered_rim_first_two_eq_pair_cov {W : Type*}
    (Q : OutcomeLaw W) (x : W→Fin 4→ℝ) :
    suffixCenteredMoment Q x {0,1}=
      suffixPairCov Q (fun r=>x r 0) (fun r=>x r 1) := by
  unfold suffixCenteredMoment suffixPairCov suffixMarginal
  let u := mean Q (fun r=>x r 0)
  let v := mean Q (fun r=>x r 1)
  have hPair (r : W) :
      (∏ i ∈ ({0,1} : Finset (Fin 4)), (x r i - mean Q (fun w => x w i))) =
        (x r 0 - u) * (x r 1 - v) := by
    have h01 : (0:Fin 4) ∉ ({1}:Finset (Fin 4)) := by decide
    rw [Finset.prod_insert h01, Finset.prod_singleton]
  simp_rw [hPair]
  change mean Q (fun r=>(x r 0-u)*(x r 1-v))=
    mean Q (fun r=>x r 0*x r 1)-u*v
  have hN : (∑ r∈Q.outcomes,Q.weight r*(u*v))=u*v := by
    rw [←Finset.sum_mul,Q.total,one_mul]
  unfold mean
  simp only [show ∀ r, Q.weight r*((x r 0-u)*(x r 1-v)) =
      Q.weight r*(x r 0*x r 1) -
      Q.weight r*x r 0*v - u*(Q.weight r*x r 1)+Q.weight r*(u*v) by intro r; ring,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, hN, ←Finset.sum_mul, ←Finset.mul_sum,
    Q.total, one_mul]
  rw [←show u = ∑ r∈Q.outcomes,Q.weight r*x r 0 from rfl,
    ←show v = ∑ r∈Q.outcomes,Q.weight r*x r 1 from rfl]
  ring

theorem suffix_pair_cov_zero_of_missing_left
    (S : Finset Offer) (g : Graph) (e f : Edge) (he : e∉g) :
    suffixPairCov (suffixLaw S g) (fun r=>pind (e∈suffixTerminal S g r))
      (fun r=>pind (f∈suffixTerminal S g r))=0 := by
  have hNo (r : SuffixRanks S g) : e∉suffixTerminal S g r :=
    fun hr=>he (mem_of_mem_scan _ _ hr)
  simp [suffixPairCov,mean,pind,hNo]

theorem suffix_pair_cov_zero_of_missing_right
    (S : Finset Offer) (g : Graph) (e f : Edge) (hf : f∉g) :
    suffixPairCov (suffixLaw S g) (fun r=>pind (e∈suffixTerminal S g r))
      (fun r=>pind (f∈suffixTerminal S g r))=0 := by
  have hNo (r : SuffixRanks S g) : f∉suffixTerminal S g r :=
    fun hr=>hf (mem_of_mem_scan _ _ hr)
  simp [suffixPairCov,mean,pind,hNo]

set_option maxHeartbeats 4500000 in
theorem actual_full_off_first_two_eq_open_wedge
    (n : ℕ) (T : Offer) (a v c d : Fin n) (h : PrefixTrace (lowerCommonSteps n))
    (hCycle : distinctCycle a v c d) (hT : faceVerts T={v.val,a.val,c.val})
    (hGood : traceGood (nativeC4Strong n) 0 (physicalCompleteGraph n) h)
    (hAC : edge a.val c.val∉host (physicalCompleteGraph n) h)
    (hVD : edge v.val d.val∉host (physicalCompleteGraph n) h) :
    let all := physicalCompleteOffers n
    let g := host (physicalCompleteGraph n) h
    suffixCenteredMoment (suffixLaw all g) (nativeRimOffReadout all g a v c d) {0,1}=
      nativeOpenWedgeCovarianceAtPrefix n T v.val a.val c.val (fun _=>1) h := by
  classical
  intro all g
  obtain ⟨hav,hac,_,hvc,hvd,_⟩ := hCycle
  let e := edge v.val a.val
  let f := edge v.val c.val
  let q := edge a.val c.val
  have hOv (r : SuffixRanks all g) := native_full_off_rank_is_on_of_missing_diagonals
      all g a v c d hac hvd hAC hVD r
  have hP (r : SuffixRanks all g) (z : Edge) :
      bit (decide (z∈suffixTerminal all g r))=pind (z∈suffixTerminal all g r) := by
    by_cases hz : z∈suffixTerminal all g r <;> simp [bit,pind,hz]
  have hFirst (r : SuffixRanks all g) :
      nativeRimOffReadout all g a v c d r 0=pind (e∈suffixTerminal all g r) := by
    simp only [nativeRimOffReadout,nativeRimEdges,Matrix.cons_val_zero,hOv]
    rw [edge_comm a.val v.val,hP]
  have hSecond (r : SuffixRanks all g) :
      nativeRimOffReadout all g a v c d r 1=pind (f∈suffixTerminal all g r) := by
    simp only [nativeRimOffReadout,nativeRimEdges,Matrix.cons_val_succ,Matrix.cons_val_zero,hOv]
    exact hP r f
  rw [centered_rim_first_two_eq_pair_cov]
  simp_rw [hFirst,hSecond]
  have hq : q∈faceEdges T :=
    edge_mem_faceEdges_iff.mpr ⟨by rw [hT]; simp,by rw [hT]; simp,fun eq=>hac (Fin.ext eq)⟩
  have hnReal : ¬Eligible g T := fun hE=>hAC (eligible_iff_edges.mp hE q (mem_faceEdges.mp hq))
  have hnQ : q∉g.toFinset := fun hM=>hAC (List.mem_toFinset.mp hM)
  have hR : seedDisabledCatalog all g T=suffixCatalog all g :=
    seed_disabled_catalog_eq_suffix_of_ineligible all g T hnReal
  by_cases hE : Eligible (q::g) T
  · unfold nativeOpenWedgeCovarianceAtPrefix
    dsimp only
    rw [if_pos ⟨hGood,hnQ,hE⟩,hR]
    exact (physical_terminal_pair_cov_rank all g e f).symm
  · have hMiss : e∉g ∨ f∉g := by
      by_contra hn
      push_neg at hn
      apply hE
      apply eligible_iff_edges.mpr
      intro z hz
      have hEdges : faceEdges T={e,f,q} :=
        faceEdges_eq_of_three (x:=v.val) (y:=a.val) (z:=c.val)
          (by rw [hT]; simp) (by rw [hT]; simp) (by rw [hT]; simp)
          (fun eq=>hav (Fin.ext eq.symm)) (fun eq=>hvc (Fin.ext eq))
          (fun eq=>hac (Fin.ext eq))
      have hz' := mem_faceEdges.mpr hz
      rw [hEdges] at hz'
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz'
      rcases hz' with rfl|rfl|rfl
      · exact List.mem_cons_of_mem _ hn.1
      · exact List.mem_cons_of_mem _ hn.2
      · exact List.mem_cons_self
    have hZ : nativeOpenWedgeCovarianceAtPrefix n T v.val a.val c.val (fun _=>1) h=0 := by
      unfold nativeOpenWedgeCovarianceAtPrefix
      dsimp only
      rw [if_neg (fun hx=>hE hx.2.2)]
    rw [hZ]
    rcases hMiss with hl|hr
    · exact suffix_pair_cov_zero_of_missing_left all g e f hl
    · exact suffix_pair_cov_zero_of_missing_right all g e f hr

end
end JSP960.TrueFourCycle
