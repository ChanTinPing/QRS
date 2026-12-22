module

public import BookJointSurvivalUniformDeletionTheorem
public import CriticalQueryCodegreeCentering
@[expose] public section

/-! The physical terminal codegree theorem supplies the off-diagonal
codegree cap for exploration on the very same labelled graph. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Filter
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity JSP960.CodegreeMomentAssembly
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.RankPermutation
open scoped Topology
noncomputable section

/-- Keep the physical labels while restricting the vertex type to `Fin n`. -/
def physicalSampleHost (n : ℕ) (g : Graph) : SimpleGraph (Fin n) where
  Adj x y := (deletionHost g).Adj x.val y.val
  symm := ⟨fun _ _ h => (deletionHost g).adj_symm h⟩
  loopless := ⟨fun x => (deletionHost g).irrefl (v := x.val)⟩

instance physicalSampleHost_decAdj (n : ℕ) (g : Graph) :
    DecidableRel (physicalSampleHost n g).Adj :=
  fun x y => deletionHost_decAdj g x.val y.val

theorem physical_terminal_sampleHost_isTriangleFree (n : ℕ)
    (r : ActualRank (physicalCompleteOffers n)) :
    NoTriangle (physicalSampleHost n (actualRankTerminal (physicalCompleteOffers n)
        (physicalCompleteGraph n) r)) := by
  classical
  let G := physicalCompleteGraph n
  have hC : Canonical G := by
    intro e he
    exact ((completeInitial_mem n e.1 e.2).mp he).1
  have hCover (t : Offer) (ht : Eligible G t) :
      ∃ j : OfferType (physicalCompleteOffers n).toList, j.val=t := by
    have hm := completeTriangleRoster_covers n G
      (fun e he => ((completeInitial_mem n e.1 e.2).mp (List.mem_toFinset.mp he)).2) t ht
    exact ⟨⟨t,List.mem_toFinset.mpr (Finset.mem_toList.mpr hm)⟩,rfl⟩
  have hT := terminalGraph_isTerminal G (completeInitial_nodup n) hC Subtype.val hCover r
  intro a b c hab hac hbc
  exact deletionHost_noTriangle hT a.val b.val c.val hab hac hbc

theorem physical_terminal_sampleHost_canonical (n : ℕ)
    (r : ActualRank (physicalCompleteOffers n)) :
    Canonical (actualRankTerminal (physicalCompleteOffers n) (physicalCompleteGraph n) r) := by
  intro e he
  have hh : e ∈ physicalCompleteGraph n := mem_of_mem_scan _ _ he
  exact ((completeInitial_mem n e.1 e.2).mp hh).1

private theorem sorted_edge_of_adjacent {g : Graph} (hC : Canonical g) {x y : ℕ}
    (h : adjacent g x y) : edge x y ∈ g := by
  rcases h with h|h
  · rw [edge_of_le (hC _ h).le]
    exact h
  · rw [edge_comm,edge_of_le (hC _ h).le]
    exact h

theorem sampleHost_codegree_le_physical_max (n : ℕ) (g : Graph) (hC : Canonical g)
    (x y : Fin n) : codegreeOff (physicalSampleHost n g) x y ≤
      (maximumCodegree (range n) g:ℝ) := by
  by_cases h : x=y
  · simp [codegreeOff,h]
  have hxy : x.val≠y.val := fun hh=>h (Fin.ext hh)
  let A : Finset ℕ := {x.val,y.val}
  have hA : A ∈ (range n).powersetCard 2 := by
    apply mem_powersetCard.mpr
    constructor
    · intro z hz
      simp only [A,mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl
      · exact mem_range.mpr x.isLt
      · exact mem_range.mpr y.isLt
    · simp [A,hxy]
  let H := physicalSampleHost n g
  let U := hostHits H x (neighbors H y)
  let C := commonNeighbors (range n) A (fun u v=>edge u v ∈ g)
  have hU : U.map ⟨Fin.val,Fin.val_injective⟩⊆C := by
    intro z hz
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hz
    have hv' : v∈neighbors H y ∧ H.Adj x v := by simpa [U,hostHits] using hv
    have hx : x.val ≠ v.val ∧ adjacent g x.val v.val := hv'.2
    have hy : y.val ≠ v.val ∧ adjacent g y.val v.val := by
      have hy' : H.Adj y v := by simpa [neighbors,hostHits] using hv'.1
      exact hy'
    simp only [C,commonNeighbors,mem_filter]
    refine ⟨mem_range.mpr v.isLt,?_,?_⟩
    · simp [A,ne_comm,hx.1,hy.1]
    · intro a ha
      simp only [A,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact sorted_edge_of_adjacent hC hx.2
      · exact sorted_edge_of_adjacent hC hy.2
  have hCount : U.card≤C.card := by
    rw [←card_map (f:=⟨Fin.val,Fin.val_injective⟩) (s:=U)]
    exact card_le_card hU
  simp only [codegreeOff,ite_eq_right h]
  change (U.card:ℝ) ≤ _
  have hm : C.card≤maximumCodegree (range n) g := by
    unfold maximumCodegree
    exact le_sup (f:=fun P => (commonNeighbors (range n) P (fun u v=>edge u v ∈ g)).card) hA
  exact_mod_cast hCount.trans hm

#print axioms physical_terminal_sampleHost_isTriangleFree
#print axioms sampleHost_codegree_le_physical_max

abbrev OriginalRank (n : ℕ) := ActualRank (physicalCompleteOffers n)

def terminalSampleHost (n : ℕ) (r : OriginalRank n) : SimpleGraph (Fin n) :=
  physicalSampleHost n (actualRankTerminal (physicalCompleteOffers n) (physicalCompleteGraph n) r)

instance terminalSampleHost_decAdj (n : ℕ) (r : OriginalRank n) :
    DecidableRel (terminalSampleHost n r).Adj :=
  physicalSampleHost_decAdj _ _

def sampleHostCodegreeFailure (n : ℕ) (B : ℝ) : ℝ := by
  classical
  exact prob (actualRankLaw (physicalCompleteOffers n))
    (fun r=>decide (∃ x y, B < codegreeOff (terminalSampleHost n r) x y))

theorem sampleHostCodegreeFailure_le (n : ℕ) (B : ℝ)
    (hscale : 0<codegreeScale n) (hB : 3*codegreeScale n≤B) :
    sampleHostCodegreeFailure n B≤uniformDeletionMaxErrorProbability 1 n := by
  classical
  rw [uniformDeletionMaxErrorProbability_eq_rank]
  unfold sampleHostCodegreeFailure
  apply prob_mono_on
  intro r _ hr
  obtain ⟨x,y,hxy⟩ := of_decide_eq_true hr
  let g := actualRankTerminal (physicalCompleteOffers n) (physicalCompleteGraph n) r
  have hMax := sampleHost_codegree_le_physical_max n g
    (physical_terminal_sampleHost_canonical n r) x y
  change B < codegreeOff (physicalSampleHost n g) x y at hxy
  have hDst : 3 < (maximumCodegree (range n) g:ℝ)/codegreeScale n :=
    (lt_div_iff₀ hscale).mpr ((hB.trans_lt hxy).trans_le hMax)
  exact decide_eq_true (show 1≤|(maximumCodegree (range n) g:ℝ)/codegreeScale n-2| from
    (show 1≤(maximumCodegree (range n) g:ℝ)/codegreeScale n-2 by linarith).trans (le_abs_self _))

theorem terminal_sampleHost_codegree_polynomial_cap {ε : ℝ} (hε : 0<ε) :
    Tendsto (fun n : ℕ=>sampleHostCodegreeFailure n ((n:ℝ)^ε)) atTop (𝓝 0) := by
  have hnat := (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop)
  have hlog := Real.tendsto_log_atTop.comp hnat
  have hll := (Real.tendsto_log_atTop.comp hlog).eventually_ge_atTop 1
  have hscale := codegreeScale_atTop.eventually_gt_atTop 0
  have hsmallR := (isLittleO_log_rpow_atTop hε).def (by norm_num : (0:ℝ)<1/3)
  have hsmall := hnat.eventually hsmallR
  have hbound : (fun n : ℕ=>sampleHostCodegreeFailure n ((n:ℝ)^ε))
       ≤ᶠ[atTop] uniformDeletionMaxErrorProbability 1 := by
    filter_upwards [hscale,hll,hsmall,hlog.eventually_gt_atTop 0] with n hs hd hm hln
    change (1:ℝ)≤Real.log (Real.log (n:ℝ)) at hd
    change ‖Real.log (n:ℝ)‖≤(1/3:ℝ)*‖(n:ℝ)^ε‖ at hm
    change 0<Real.log (n:ℝ) at hln
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hln,abs_of_nonneg (by positivity)] at hm
    refine sampleHostCodegreeFailure_le n _ hs ?_
    have hdpos : 0<Real.log (Real.log (n:ℝ)) := zero_lt_one.trans_le hd
    have hscalele : codegreeScale n≤Real.log (n:ℝ) := by
      unfold codegreeScale
      apply (div_le_iff₀ hdpos).mpr
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hd hln.le
    linarith
  have hpos (n : ℕ) : 0≤sampleHostCodegreeFailure n ((n:ℝ)^ε) := by
    classical
    unfold sampleHostCodegreeFailure prob
    exact sum_nonneg fun w hw=> mul_nonneg ((actualRankLaw _).weight_nonneg w hw) (by
      change 0 ≤ bit (decide _)
      unfold bit
      split <;> norm_num)
  exact squeeze_zero' (Eventually.of_forall hpos) hbound
    (uniformDeletion_max_common_neighbours 1 one_pos)

#print axioms terminal_sampleHost_codegree_polynomial_cap

end
end JSP960.CriticalQuery.FixedSample
