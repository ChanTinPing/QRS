module

public import CriticalQueryActualOldFiveMarkMoment
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {A : AbstractOrdinalFIFO}

def actualFivePieceCount (A : AbstractOrdinalFIFO) (hA : ordinalInvariant A) (m : ℕ)
    (t : Fin 5→Fin A.known) : ℕ :=
  (univ.image (actualStencilMarkPiece A hA m t)).card

def fivePatternFactor (cap m j : ℕ) : ℕ :=
  (j^5*5^j)*((cap+2)^(20*(m+1)))^5

theorem actual_five_few_pieces_count (A : AbstractOrdinalFIFO) (cap : ℕ)
    (hCap : ordinalCapInvariant A cap) (m j : ℕ) (F : Finset (Fin 5→Fin A.known)) :
    (F.filter (fun t=>actualFivePieceCount A hCap.1 m t≤j)).card≤A.known^j*fivePatternFactor cap m j := by
  have H := actual_ordinal_stencil_up_to_pieces A cap hCap m j
    (F.filter (fun t=>actualFivePieceCount A hCap.1 m t≤j))
    (fun t ht=>(mem_filter.mp ht).2)
  simp only [Fintype.card_fin] at H
  simpa only [fivePatternFactor,mul_assoc,mul_comm,mul_left_comm] using H

theorem actual_frozen_old_overlap_finite_sum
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
    (hCap : ordinalCapInvariant A Wh.cap)
    (m : ℕ) (hMix : (FixedRawHostWindow.ω G Wh)^m*(2*(Fintype.card V:ℝ))≤1)
    (F : Finset (Fin 5→Fin A.known)) :
    let Q := orderedFixedReferenceCounts G T W n h a
    let E := actualIsolatedTripleRate (V:=V) Wh.Δ Wh.B (10*(m+1))
    let C := ((2:ℝ)^m*4)^(10*(m+1))
    (∑ t∈F,pathMean Q (fun w=>actualFiveOverlapMoment G
      (chronologicalOrderedBirths (finalHistory n h (zipCountLabels n a w))) d t))≤
      C*((A.known:ℝ)^5*E^2+
        (A.known:ℝ)^3*(fivePatternFactor Wh.cap m 3:ℝ)*Wh.B*E+
        (A.known:ℝ)^2*(fivePatternFactor Wh.cap m 2:ℝ)*(Wh.B:ℝ)^2) := by
  classical
  let Q := orderedFixedReferenceCounts G T W n h a
  let E := actualIsolatedTripleRate (V:=V) Wh.Δ Wh.B (10*(m+1))
  let C := ((2:ℝ)^m*4)^(10*(m+1))
  let U := fun t=>actualFivePieceCount A hCap.1 m t
  let X (t : Fin 5→Fin A.known) := pathMean Q (fun w=>actualFiveOverlapMoment G
    (chronologicalOrderedBirths (finalHistory n h (zipCountLabels n a w))) d t)
  have hE : 0≤E := by unfold E actualIsolatedTripleRate; positivity
  have hM : 0≤(Wh.B:ℝ)*E := mul_nonneg (by positivity) hE
  have hC : 0≤C := by dsimp [C]; positivity
  have hTerm (t : Fin 5→Fin A.known) :
      X t≤C*(E^2+(if U t≤3 then (Wh.B:ℝ)*E else 0)+(if U t≤2 then (Wh.B:ℝ)^2 else 0)) := by
    by_cases hT : actualValidDoubleTriple t
    · have H := actual_frozen_five_mark_overlap (hA:=hCap.1) G Wh T W d h n a hL hLen hAct
        hHalfRoot hHalfChild hNoEarlier hF m hMix t hT
      change X t≤C*(if 4≤U t then E^2 else if 3≤U t then (Wh.B:ℝ)*E else (Wh.B:ℝ)^2) at H
      apply H.trans
      apply mul_le_mul_of_nonneg_left _ hC
      by_cases hh : 4≤U t
      · simp [hh,show ¬U t≤3 by omega,show ¬U t≤2 by omega]
      · by_cases hm : 3≤U t
        · simp [hh,hm,show U t≤3 by omega,show ¬U t≤2 by omega, sq_nonneg]
        · have hb : U t≤2 := by omega
          simp [hh,hm,hb,hb.trans (by decide : 2≤3),add_nonneg (sq_nonneg _) hM]
    · have hZero : X t=0 := by
        simp only [X,actual_five_overlap_moment_fails_zero G _ d t hT,pathMean,mul_zero,sum_const_zero]
      rw [hZero]
      refine mul_nonneg hC (add_nonneg (add_nonneg (sq_nonneg _) ?_) ?_)
      · split <;> first | exact hM | exact le_rfl
      · split <;> first | exact sq_nonneg _ | exact le_rfl
  have hCount (j : ℕ) :
      ((F.filter (fun t=>U t≤j)).card:ℝ)≤(A.known:ℝ)^j*(fivePatternFactor Wh.cap m j:ℝ) := by
    exact_mod_cast actual_five_few_pieces_count A Wh.cap hCap m j F
  have hTotal : (F.card:ℝ)≤(A.known:ℝ)^5 := by
    have hh := card_le_card (subset_univ F)
    simp only [card_univ,Fintype.card_fun,Fintype.card_fin] at hh
    exact_mod_cast hh
  change (∑ t∈F,X t)≤_
  calc
    _ ≤ ∑ t∈F,C*(E^2+(if U t≤3 then (Wh.B:ℝ)*E else 0)+(if U t≤2 then (Wh.B:ℝ)^2 else 0)) :=
      sum_le_sum (fun t _=>hTerm t)
    _ = C*((F.card:ℝ)*E^2+((F.filter (fun t=>U t≤3)).card:ℝ)*((Wh.B:ℝ)*E)+
        ((F.filter (fun t=>U t≤2)).card:ℝ)*(Wh.B:ℝ)^2) := by
      rw [←mul_sum,sum_add_distrib,sum_add_distrib,←sum_filter,←sum_filter]
      simp only [sum_const,nsmul_eq_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hC
      calc
        _ ≤ (A.known:ℝ)^5*E^2+
            ((A.known:ℝ)^3*(fivePatternFactor Wh.cap m 3:ℝ))*((Wh.B:ℝ)*E)+
            ((A.known:ℝ)^2*(fivePatternFactor Wh.cap m 2:ℝ))*(Wh.B:ℝ)^2 :=
          add_le_add (add_le_add (mul_le_mul_of_nonneg_right hTotal (sq_nonneg _))
            (mul_le_mul_of_nonneg_right (hCount 3) hM))
            (mul_le_mul_of_nonneg_right (hCount 2) (sq_nonneg _))
        _ = _ := by ring

#print axioms actual_frozen_old_overlap_finite_sum
end
end JSP960.CriticalQuery.FixedSample
