module

public import TrueFourCycleRestoreLiteralProbeRebase
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Set MeasureTheory JSP960.BookPrivateCavity JSP960.BookSingleSurvival.OffPathTiming
open scoped BigOperators Classical
noncomputable section

def restoreSupportedBenchmarkCut (live : Finset (Fin 4)) (D : ℝ)
    (i : RestorePorts) (r : Option ℝ) : ℝ :=
  match r,i with
  | none,_ => 1
  | some t,.inr _ => benchmark D t
  | some t,.inl a => if a∈live then benchmark D t else 0

def restoreGateInnerPolynomial (c : ℝ) (K : Finset (Fin 4)) (gate : RestorePorts→Option ℝ)
    (w : RestorePorts→Option ℝ→ℝ) : ℝ :=
  -∑ J : Finset (Fin 4), if (J∩K).Nonempty then
    (-c)^Jᶜ.card*(∏ i,w i (restoreBoostedProbe J gate i)) else 0

/-- A single signed gate polynomial after actual conditional product
    integration. All discarded terms have zero mass because a requested
    terminal slot is physically absent. There is no abs before the
    conditioned signed finite sum. -/
theorem restore_gate_probe_calibrated_at_mark
    (K l : Finset (Fin 4)) (hK : K⊆l) (ν : RestorePorts→Measure ℝ)
    (c D ε t : ℝ) (hD : 0<D) (hc0 : 0≤c) (hc : c≤2*benchmark D 1)
    (hε0 : 0≤ε) (hε : ε≤1/10) (ht : t∈Icc (0:ℝ) 1)
    (hNull : ∀ i∉l,∀ u∈Icc (0:ℝ) 1,offLifetimeTail (ν (.inl i)) u=0)
    (hRel : ∀ i,∀ u∈Icc (0:ℝ) 1,((∃ a∈l,i=.inl a) ∨ i=.inr ()) →
        |offLifetimeTail (ν i) u-benchmark D u|≤ε*benchmark D u) :
    |restoreGateInnerPolynomial c K (restoreGateProbe K t) (fun i r=>restoreCutLaw (ν i) r)-
      restoreGateInnerPolynomial c K (restoreGateProbe K t) (restoreSupportedBenchmarkCut l D)|≤
        2560*ε*c^(4-l.card)*(benchmark D 1)^l.card*benchmark D t := by
  let gate := restoreGateProbe K t
  let x := fun (i : RestorePorts) (r : Option ℝ)=>restoreCutLaw (ν i) r
  let y := restoreSupportedBenchmarkCut l D
  let B := 160*ε*c^(4-l.card)*(benchmark D 1)^l.card*benchmark D t
  have hB : 0≤B := by
    unfold B
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hε0) (pow_nonneg hc0 _))
      (pow_nonneg (benchmark_pos hD.le (by norm_num)).le _)) (benchmark_pos hD.le ht.1).le
  have hMon (J : Finset (Fin 4)) :
      |(if (J∩K).Nonempty then (-c)^Jᶜ.card*(∏ i,x i (restoreBoostedProbe J gate i)) else 0)-
        (if (J∩K).Nonempty then (-c)^Jᶜ.card*(∏ i,y i (restoreBoostedProbe J gate i)) else 0)|≤B := by
    by_cases hJK : (J∩K).Nonempty
    · rw [ite_eq_left hJK,ite_eq_left hJK,←mul_sub,abs_mul,abs_pow,abs_neg,abs_of_nonneg hc0,
        Finset.card_compl,Fintype.card_fin]
      by_cases hj : J⊆l
      · let W := J∪K
        let r := restoreBoostedProbe J gate
        have hW : W⊆l := Finset.union_subset hj hK
        have hRim (i : Fin 4) : r (.inl i)=if i∈J then some 1 else if i∈K then some t else none := by
          by_cases hJ : i∈J <;> by_cases hK : i∈K <;>
            simp [r,restoreBoostedProbe,restoreRimSlotCut,gate,restoreGateProbe,restoreJoinCut,hJ,hK,max_eq_left ht.2]
        have hChord : r (.inr ())=some t := rfl
        have hW' (i : Fin 4) : r (.inl i)≠none ↔ i∈W := by
          rw [hRim]
          by_cases hJ : i∈J <;> by_cases hK : i∈K <;> simp [W,hJ,hK]
        have hWin (i : RestorePorts) (u : ℝ) (hu : r i=some u) : u∈Icc (0:ℝ) 1 := by
          cases i with
          | inl i =>
            rw [hRim] at hu
            by_cases hJ : i∈J
            · rw [ite_eq_left hJ] at hu
              rw [←Option.some.inj hu]
              exact ⟨by norm_num,le_rfl⟩
            · rw [ite_eq_right hJ] at hu
              by_cases hKi : i∈K
              · rw [ite_eq_left hKi] at hu
                exact Option.some.inj hu ▸ ht
              · rw [ite_eq_right hKi] at hu
                contradiction
          | inr i =>
            cases i
            rw [hChord] at hu
            exact Option.some.inj hu ▸ ht
        have hY : (∏ i,y i (r i)) = ∏ i,restoreBenchmarkCut D (r i) := by
          apply Finset.prod_congr rfl
          intro i _
          cases i with
          | inl i =>
            cases hr : r (.inl i) with
            | none => simp [y,restoreSupportedBenchmarkCut,restoreBenchmarkCut]
            | some t =>
              have hM := hW ((hW' i).mp (by rw [hr]; simp))
              simp [y,restoreSupportedBenchmarkCut,restoreBenchmarkCut,hM]
          | inr i => cases i; simp [y,restoreSupportedBenchmarkCut,restoreBenchmarkCut,hChord]
        change c^(4-J.card)*|(∏ i,x i (r i))-(∏ i,y i (r i))|≤B
        rw [hY]
        exact restore_literal_probe_rebase l J W (subset_union_left) hW ν r t D c ε hD hc0 hc
          hε0 hε hW' hChord hWin (fun i hi=>by simp [hRim,hi])
          (fun i u hu=>hRel i u (hWin i u hu) (by
            cases i with
            | inl i => exact Or.inl ⟨i,hW ((hW' i).mp (by rw [hu]; simp)),rfl⟩
            | inr i => cases i; exact Or.inr rfl))
      · obtain ⟨i,hi,hn⟩ := Finset.not_subset.mp hj
        have hr : restoreBoostedProbe J gate (.inl i)=some 1 := by
          have hKi : i∉K := fun h=>hn (hK h)
          simp [restoreBoostedProbe,restoreRimSlotCut,gate,restoreGateProbe,restoreJoinCut,hi,hKi]
        have hX : (∏ i,x i (restoreBoostedProbe J gate i))=0 :=
          Finset.prod_eq_zero (Finset.mem_univ (.inl i)) (by simp [x,hr,restoreCutLaw,hNull i hn 1])
        have hY : (∏ i,y i (restoreBoostedProbe J gate i))=0 :=
          Finset.prod_eq_zero (Finset.mem_univ (.inl i)) (by simp [y,hr,restoreSupportedBenchmarkCut,hn])
        simp [hX,hY,hB]
    · simp [hJK,hB]
  unfold restoreGateInnerPolynomial
  rw [show ∀ a b : ℝ,-a- -b=-(a-b) by intros; ring,abs_neg,←Finset.sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun J _=>hMon J)).trans_eq ?_)
  simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_finset,Fintype.card_fin]
  norm_num [B]
  ring

end
end JSP960.TrueFourCycle
