module

public import CriticalQueryActualStencilThreeMoments
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {A : AbstractOrdinalFIFO} {hA : ordinalInvariant A}

def actualFiveMarks (t : Fin 5→Fin A.known) := actualStencilMarkSet A t

def actualFiveMark (t : Fin 5→Fin A.known) (i : Fin 5) : ↥(actualFiveMarks t) :=
  ⟨t i,mem_image_of_mem _ (mem_univ i)⟩

def actualFiveX (t : Fin 5→Fin A.known) : Finset ↥(actualFiveMarks t) :=
  {actualFiveMark t 1,actualFiveMark t 2,actualFiveMark t 0}

def actualFiveY (t : Fin 5→Fin A.known) : Finset ↥(actualFiveMarks t) :=
  {actualFiveMark t 3,actualFiveMark t 4,actualFiveMark t 0}

def actualValidDoubleTriple (t : Fin 5→Fin A.known) : Prop :=
  t 1≠t 2 ∧ t 1≠t 0 ∧ t 2≠t 0 ∧ t 3≠t 4 ∧ t 3≠t 0 ∧ t 4≠t 0

theorem actual_five_sets_cards (t : Fin 5→Fin A.known) (hT : actualValidDoubleTriple t) :
    (actualFiveX t).card=3 ∧ (actualFiveY t).card=3 ∧
      (actualFiveX t∩actualFiveY t).Nonempty := by
  have neq (i j : Fin 5) (h : t i≠t j) : actualFiveMark t i≠actualFiveMark t j :=
    fun hh=>h (congrArg Subtype.val hh)
  refine ⟨?_,?_,⟨actualFiveMark t 0,by simp [actualFiveX,actualFiveY]⟩⟩
  · simp [actualFiveX,card_insert_of_notMem,neq 1 2 hT.1,neq 1 0 hT.2.1,neq 2 0 hT.2.2.1]
  · simp [actualFiveY,card_insert_of_notMem,neq 3 4 hT.2.2.2.1,neq 3 0 hT.2.2.2.2.1,neq 4 0 hT.2.2.2.2.2]

theorem actual_five_mark_set_card (t : Fin 5→Fin A.known) : (actualFiveMarks t).card≤5 :=
  (card_image_le (s:=univ) (f:=t)).trans_eq (by simp)

theorem actual_five_pieces_equal (hA : ordinalInvariant A) (m : ℕ) (t : Fin 5→Fin A.known) :
    ((actualFiveX t∪actualFiveY t).image (actualPieceOfMark (hA:=hA) (m:=m))).card=
      (univ.image (actualStencilMarkPiece A hA m t)).card := by
  classical
  congr 1
  ext p
  constructor
  · rintro hz
    obtain ⟨x,hx,hpx⟩:=mem_image.mp hz
    have he : ∃ i : Fin 5,x=actualFiveMark t i := by
      have hh := x.property
      obtain ⟨i,_,he⟩:=mem_image.mp hh
      exact ⟨i,Subtype.ext he.symm⟩
    obtain ⟨i,rfl⟩:=he
    exact mem_image.mpr ⟨i,mem_univ _,hpx⟩
  · rintro hz
    obtain ⟨i,_,hp⟩:=mem_image.mp hz
    refine mem_image.mpr ⟨actualFiveMark t i,?_,hp⟩
    fin_cases i <;> simp [actualFiveX,actualFiveY]

def actualFiveOverlapMoment (G : SimpleGraph V) [DecidableRel G.Adj] (labels : List V) (d : V)
    (t : Fin 5→Fin A.known) : ℝ :=
  distinctTriplePayoff G (labels.getD (t 1).val d) (labels.getD (t 2).val d) (labels.getD (t 0).val d)*
    distinctTriplePayoff G (labels.getD (t 3).val d) (labels.getD (t 4).val d) (labels.getD (t 0).val d)

theorem actual_five_overlap_moment_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (labels : List V)
    (d : V) (t : Fin 5→Fin A.known) : 0≤actualFiveOverlapMoment G labels d t :=
  mul_nonneg (distinct_triple_payoff_nonneg _ _ _ _) (distinct_triple_payoff_nonneg _ _ _ _)

theorem actual_five_overlap_moment_fails_zero (G : SimpleGraph V) [DecidableRel G.Adj] (labels : List V)
    (d : V) (t : Fin 5→Fin A.known) (hT : ¬actualValidDoubleTriple t) :
    actualFiveOverlapMoment G labels d t=0 := by
  by_contra hn
  have h1 : t 1≠t 2 := fun he=>hn (by simp [actualFiveOverlapMoment,distinctTriplePayoff,he])
  have h2 : t 1≠t 0 := fun he=>hn (by simp [actualFiveOverlapMoment,distinctTriplePayoff,he])
  have h3 : t 2≠t 0 := fun he=>hn (by simp [actualFiveOverlapMoment,distinctTriplePayoff,he])
  have h4 : t 3≠t 4 := fun he=>hn (by simp [actualFiveOverlapMoment,distinctTriplePayoff,he])
  have h5 : t 3≠t 0 := fun he=>hn (by simp [actualFiveOverlapMoment,distinctTriplePayoff,he])
  have h6 : t 4≠t 0 := fun he=>hn (by simp [actualFiveOverlapMoment,distinctTriplePayoff,he])
  exact hT ⟨h1,h2,h3,h4,h5,h6⟩

include hA in
set_option maxHeartbeats 2000000 in
theorem actual_frozen_five_mark_overlap
    (G : SimpleGraph V) [DecidableRel G.Adj] (Wh : FixedRawHostWindow G)
    (T : CanonicalCursor V) (W : ℕ) (d : V)
    (h : List (IntegerAction W×OrderedArrival W V)) (n : ℕ) (a : Path (IntegerAction W) n)
    (hL : PairReplayLedger G T W d Wh.r Wh.cap h)
    (hLen : h.length+n≤Wh.K)
    (hAct : ordinalCountScriptGood Wh.cap n (h.map Prod.fst) a)
    (hHalfRoot : 2*(Wh.K*Wh.Δ+Wh.K)≤Fintype.card V)
    (hHalfChild : ∀ w,2*(Wh.K*Wh.B+Wh.K+Wh.cap)≤(neighbors G w).card)
    (hNoEarlier : (chronologicalOrderedBirths h).length=0)
    (hF : A=ordinalFromCounts (finalHistory n (h.map Prod.fst) a))
    (m : ℕ) (hMix : (FixedRawHostWindow.ω G Wh)^m*(2*(Fintype.card V:ℝ))≤1)
    (t : Fin 5→Fin A.known) (hT : actualValidDoubleTriple t) :
    let Q := orderedFixedReferenceCounts G T W n h a
    let k := (univ.image (actualStencilMarkPiece A hA m t)).card
    let E := actualIsolatedTripleRate (V:=V) Wh.Δ Wh.B (10*(m+1))
    pathMean Q (fun w=>actualFiveOverlapMoment G
      (chronologicalOrderedBirths (finalHistory n h (zipCountLabels n a w))) d t)≤
      ((2:ℝ)^m*4)^(10*(m+1))*(if 4≤k then E^2 else if 3≤k then (Wh.B:ℝ)*E else (Wh.B:ℝ)^2) := by
  obtain ⟨hX,hY,hXY⟩:=actual_five_sets_cards t hT
  have H := actual_frozen_triple_square_term_by_its_pieces (hA:=hA) G Wh T W d h n a hL hLen hAct
    hHalfRoot hHalfChild hNoEarlier hF hMix (actualFiveX t) (actualFiveY t) hX hY hXY
  simp only [actualFiveX,actualFiveY,triple_set_payoff_in_order] at H
  have hTarget := actual_five_pieces_equal hA m t
  dsimp only at H ⊢
  simp only [actualFiveX,actualFiveY] at hTarget
  simp only [hTarget] at H
  apply H.trans
  have hc : 2*(actualFiveMarks t).card*(m+1)≤10*(m+1) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (actual_five_mark_set_card t))
  have hM : ((2:ℝ)^m*4)^(2*(actualFiveMarks t).card*(m+1))≤((2:ℝ)^m*4)^(10*(m+1)) := by
    apply pow_le_pow_right₀ _ hc
    have hd : 1≤(2:ℝ)^m:=one_le_pow₀ (by norm_num)
    linarith
  have hE : actualIsolatedTripleRate (V:=V) Wh.Δ Wh.B (2*(actualFiveMarks t).card*(m+1))≤
      actualIsolatedTripleRate (V:=V) Wh.Δ Wh.B (10*(m+1)) :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hc)
      (by positivity)) (by positivity)
  have hNon (J : ℕ) : 0≤actualIsolatedTripleRate (V:=V) Wh.Δ Wh.B J := by
    unfold actualIsolatedTripleRate
    positivity
  by_cases hh : 4≤(univ.image (actualStencilMarkPiece A hA m t)).card
  · simp only [ite_eq_left hh]
    exact mul_le_mul hM (pow_le_pow_left₀ (hNon _) hE _) (by positivity) (by positivity)
  · simp only [ite_eq_right hh]
    by_cases hm : 3≤(univ.image (actualStencilMarkPiece A hA m t)).card
    · simp only [ite_eq_left hm]
      exact mul_le_mul hM (mul_le_mul_of_nonneg_left hE (by positivity))
        (mul_nonneg (by positivity) (hNon _)) (by positivity)
    · simp only [ite_eq_right hm]
      exact mul_le_mul_of_nonneg_right hM (by positivity)

#print axioms actual_frozen_five_mark_overlap
end
end JSP960.CriticalQuery.FixedSample
