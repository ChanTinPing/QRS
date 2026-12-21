module

public import CriticalQueryTrueRankReadGuard
@[expose] public section

/-! Bound the genuine squared-mean term by the degree energy of already
processed labels, the signed old column, and finite population quantities.
Only the true old-square term remains to be paid by its separate tail. -/
namespace JSP960.CriticalQuery.Predictable
open Finset FIFO FixedSample TrueChronology
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem actual_smooth_mean_from_processed_energy
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} {K r : ℕ} (C : TrueChronology G univ S K)
    (T : CanonicalCursor V) (tr : Path (Arrival (V:=V)) K) (hSize : S.card=r)
    (x0 : V) (D H Q B J M δ X : ℝ)
    (hN : 0<Fintype.card V) (hD : 0≤D) (hH : 0<H) (hQ : 0≤Q)
    (hB : 0≤B) (hJ : 0≤J) (hδ : 0≤δ)
    (hCode : ∀ x y,x≠y→codegreeOff G y x≤B)
    (hDeg : ∀ x,|degreeReal G x-D|≤δ)
    (hCursor : ∀ i : Fin K, C.state i.val=(truePathCursor G T K tr i.val).state ∧
      (truePathCursor G T K tr i.val).quota=(S∩(truePathCursor G T K tr i.val).state.unseen).card)
    (hRoot : ∀ i : Fin K,((C.state i.val).roots.card:ℝ)≤J)
    (hPop : ∀ i : Fin K,H≤((truePathCursor G T K tr i.val).state.unseen.card:ℝ))
    (hQcap : ∀ i : Fin K,cursorQ (truePathCursor G T K tr i.val)≤Q)
    (hMcap : ∀ x,((hostHits G x S).card:ℝ)≤M)
    (hOld : ∀ i∈C.popIndices,
      |(ordinaryRawCode C x0 i:ℝ)-(D^2/(Fintype.card V:ℝ))*((C.state i).processed.card:ℝ)|≤X) :
    let N := (Fintype.card V:ℝ)
    let E := (K:ℝ)^2*B/2+J+(K:ℝ)*δ
    let b := (Q*X)^2+(Q*M)^2+((r:ℝ)*D/N*(E/H))^2
    (∑ i : Fin K,visibleRowMeanSquare G r (D/N) (truePathCursor G T K tr i.val)) -
      5*(∑ i∈range K,actualCursorOldSquare G univ (truePathCursor G T K tr i)) ≤
      5*(Q^2*(∑ x∈(C.state K).processed,(degreeReal G x-D)^2)+(K:ℝ)*b) := by
  dsimp only
  let N : ℝ := Fintype.card V
  let E := (K:ℝ)^2*B/2+J+(K:ℝ)*δ
  let b := (Q*X)^2+(Q*M)^2+((r:ℝ)*D/N*(E/H))^2
  have hE : 0≤E := by dsimp [E]; positivity
  have hb : 0≤b := by dsimp [b]; positivity
  have hN' : 0<N := Nat.cast_pos.mpr hN
  have hRow (i : Fin K) :
      visibleRowMeanSquare G r (D/N) (truePathCursor G T K tr i.val) ≤ 5*(Q^2*
        C.tallyMove x0 (fun x=>(degreeReal G x-D)^2) i.val+
        actualCursorOldSquare G univ (truePathCursor G T K tr i.val)+ b) := by
    let U := truePathCursor G T K tr i.val
    obtain ⟨hSame,hQuota⟩ := hCursor i
    change C.state i.val=U.state at hSame
    change U.quota=(S∩U.state.unseen).card at hQuota
    have hInv := C.invariant (subset_univ _) i.val i.isLt.le
    rw [hSame] at hInv
    have hHC : H≤(U.state.unseen.card:ℝ) := hPop i
    have hPos : 0<U.state.unseen.card := Nat.cast_pos.mp (hH.trans_le hHC)
    have hq0 : 0≤cursorQ U := by unfold cursorQ; positivity
    have hqr : cursorQ U≤Q := hQcap i
    have hQnat : U.quota≤r := by
      rw [hQuota,←hSize]
      exact card_le_card inter_subset_left
    cases hCurrent : U.state.queue.current with
    | nil =>
      have hNext := hInv.2.2.2.2.2.2.2 hCurrent
      have hn : i.val∉C.popIndices := by
        simp [popIndices,hSame,active,hCurrent,hNext]
      change visibleRowMeanSquare G r (D/N) U≤5*(Q^2*C.tallyMove x0 _ i.val+actualCursorOldSquare G univ U+b)
      simp only [visibleRowMeanSquare,actualCursorOldSquare,hCurrent,tallyMove,if_neg hn,mul_zero,zero_add]
      positivity
    | cons x old =>
      obtain ⟨hi,hx⟩ := canonical_host_pop_head G C U i hSame x old hCurrent
      have hs := true_canonical_visible_mean_split G C U i hSame hQuota hSize x old hCurrent D hN hPos
      dsimp only at hs
      have h1 : (cursorQ U*(degreeReal G x-D))^2≤Q^2*(degreeReal G x-D)^2 := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq0 hqr _) (sq_nonneg _)
      have h2 : (cursorQ U*((ordinaryRawCode C x i.val:ℝ)-
          (D^2/N)*((C.state i.val).processed.card:ℝ)))^2≤(Q*X)^2 := by
        have hOld' := hOld i.val hi
        have he : ordinaryRawCode C x i.val=ordinaryRawCode C x0 i.val := by
          simp [ordinaryRawCode, parent, active, hSame, hCurrent]
        rw [he,←sq_abs (cursorQ U * _),abs_mul,abs_of_nonneg hq0]
        exact pow_le_pow_left₀ (by positivity) (mul_le_mul hqr hOld' (abs_nonneg _) hQ) _
      have h3 : (cursorQ U*(newlyForcedLoss C x i.val:ℝ))^2≤(Q*M)^2 := by
        have hf := (Nat.cast_le (α:=ℝ)).mpr (ordinary_forced_loss_cap C (subset_univ _) x i.val hi)
        have hF := hf.trans (hMcap (C.parent x i.val))
        exact pow_le_pow_left₀ (by positivity) (mul_le_mul hqr hF (Nat.cast_nonneg _) hQ) _
      let P := (C.state i.val).processed
      let R := (C.state i.val).roots
      have hSeen1 := centered_population_exposure G (univ : Finset V) P R B δ D hB hCode (fun x _=>hDeg x)
      have hSeen2 : |(trueExposed C i.val:ℝ)-D*(P.card:ℝ)|≤E := by
        rw [← C.population i.val i.isLt.le,card_univ,mul_comm (P.card:ℝ) D] at hSeen1
        dsimp only [trueExposed,P,R] at *
        rw [card_univ]
        apply hSeen1.trans
        have hk : ((C.state i.val).processed.card:ℝ)≤K :=
          Nat.cast_le.mpr ((C.processed_card i.val i.isLt.le).trans i.isLt.le)
        have ht := add_le_add (add_le_add (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hk 2) hB)
          (by norm_num : (0:ℝ)≤2)) (hRoot i)) (mul_le_mul_of_nonneg_right hk hδ)
        exact ht
      have hDen : N-(trueExposed C i.val:ℝ)=(U.state.unseen.card:ℝ) := by
        have he := true_exposed_identity C i.val i.isLt.le
        rw [card_univ,hSame] at he
        exact he
      have hRatio : |((trueExposed C i.val:ℝ)-D*(P.card:ℝ))/(N-(trueExposed C i.val:ℝ))|≤E/H := by
        rw [hDen,abs_div,abs_of_nonneg (Nat.cast_nonneg U.state.unseen.card : 0≤(U.state.unseen.card:ℝ))]
        exact (div_le_div_of_nonneg_right hSeen2 (Nat.cast_nonneg _)).trans
          (div_le_div_of_nonneg_left hE hH hHC)
      have h4 : ((((U.quota:ℝ)*D/N)*(((trueExposed C i.val:ℝ)-D*(P.card:ℝ))/
          (N-(trueExposed C i.val:ℝ))))^2)≤(((r:ℝ)*D/N*(E/H))^2) := by
        rw [←sq_abs (((U.quota:ℝ)*D/N)*_),abs_mul,abs_of_nonneg (by positivity : 0≤(U.quota:ℝ)*D/N)]
        apply pow_le_pow_left₀ (by positivity)
        exact mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr hQnat) hD) hN'.le) hRatio (abs_nonneg _) (by positivity)
      have ht : C.tallyMove x0 (fun z=>(degreeReal G z-D)^2) i.val=(degreeReal G x-D)^2 := by
        simp [tallyMove,hi,parent,active,hSame,hCurrent]
      rw [ht]
      dsimp only [b,P] at h4 ⊢
      exact hs.trans (by linarith only [h1,h2,h3,h4])
  have hS := sum_le_sum (s:=univ) (fun i _=>hRow i)
  simp only [sum_mul,sum_add_distrib,←mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hS
  rw [Fin.sum_univ_eq_sum_range (fun i=>C.tallyMove x0 (fun x=>(degreeReal G x-D)^2) i),
    C.tally_processed_sum (subset_univ _) x0 (fun x=>(degreeReal G x-D)^2) K (le_refl K),
    Fin.sum_univ_eq_sum_range (fun i=>actualCursorOldSquare G univ (truePathCursor G T K tr i))] at hS
  change (∑ i : Fin K,visibleRowMeanSquare G r (D/N) (truePathCursor G T K tr i.val)) -
    5*(∑ i∈range K,actualCursorOldSquare G univ (truePathCursor G T K tr i)) ≤
    5*(Q^2*(∑ x∈(C.state K).processed,(degreeReal G x-D)^2)+(K:ℝ)*b)
  linarith only [hS]

#print axioms actual_smooth_mean_from_processed_energy
end
end JSP960.CriticalQuery.Predictable
