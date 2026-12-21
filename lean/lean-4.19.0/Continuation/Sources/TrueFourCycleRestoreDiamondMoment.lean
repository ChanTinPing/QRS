module

public import TrueFourCycleRestoreDiamondGeometry
public import TrueFourCycleRestoreGuardedSpread
public import BookPrivateCavitySameMStaticDualMomentEndpoint
public import BookPrivateCavitySameMOverlap
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Filter Set JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM
open JSP960.CodegreeMomentAssembly JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.PrefixMixture JSP960.RemovalProcess JSP960.TerminalInvariants
open scoped BigOperators Topology Classical
noncomputable section

def restoreDiamondCount {n : ℕ} (g : Graph) : ℝ :=
  literalPositiveCount (fun f : Fin 4 ↪ Fin n => fun h : Graph=>decide (restoreDiamondSeed f⊆h.toFinset)) g

def restoreGuardedDiamondCount (n : ℕ) (a : ℝ) (w : PrefixTrace (lowerCommonSteps n)) : ℝ :=
  literalPositiveCount (fun f : Fin 4 ↪ Fin n => restoreGuardedSeed n a (restoreDiamondSeed f)) w

theorem restore_diamond_guarded_exact (n : ℕ) (a : ℝ) (w : PrefixTrace (lowerCommonSteps n))
    (hw : traceGood (t4ActualGood n a) 0 (physicalCompleteGraph n) w) :
    restoreGuardedDiamondCount n a w = restoreDiamondCount (n:=n) (host (physicalCompleteGraph n) w) := by
  simp only [restoreGuardedDiamondCount,restoreDiamondCount,literalPositiveCount,restoreGuardedSeed,bareSeed,
    hw,decide_true,Bool.true_and]

theorem restore_weightedTest_eq_prob {X : Type*} [Fintype X] [DecidableEq X]
    (Q : OutcomeLaw X) (e : X→Bool) : weightedTest (fullWeight Q) e = prob Q e := by
  unfold weightedTest prob
  calc
    _ = ∑ x∈Q.outcomes,(if e x then fullWeight Q x else 0) := by
      symm
      apply sum_subset (subset_univ _)
      intro x _ hx
      simp [fullWeight,hx]
    _ = _ := by
      apply sum_congr rfl
      intro x hx
      cases hb : e x <;> simp [fullWeight,hx,hb,bit]

/-- Use the actual finite outcome support for moments of an accepted prefix. -/
abbrev restoreOutcomeWeight {X : Type*} (Q : OutcomeLaw X) (x : Q.outcomes) : ℝ :=
  Q.weight x.val

theorem restore_outcome_weight_total {X : Type*} (Q : OutcomeLaw X) :
    ∑ x, restoreOutcomeWeight Q x = 1 := by
  rw [univ_eq_attach, sum_attach Q.outcomes Q.weight]
  exact Q.total

theorem restore_weightedTest_on_support_eq_prob {X : Type*}
    (Q : OutcomeLaw X) (e : X → Bool) :
    weightedTest (restoreOutcomeWeight Q) (e ∘ Subtype.val) = prob Q e := by
  unfold weightedTest prob
  change (∑ x : Q.outcomes, if e x.val then Q.weight x.val else 0) = _
  rw [univ_eq_attach, sum_attach Q.outcomes (fun x => if e x then Q.weight x else 0)]
  apply sum_congr rfl
  intro x _
  cases h : e x <;> simp [h, bit]

theorem restore_weightedTest_and_eq_union (n : ℕ) (a : ℝ) (F G : Finset Edge) :
    weightedTest (restoreOutcomeWeight (restorePrefixLaw n))
      ((fun w => restoreGuardedSeed n a F w && restoreGuardedSeed n a G w) ∘ Subtype.val) =
      prob (restorePrefixLaw n) (restoreGuardedSeed n a (F∪G)) := by
  rw [restore_weightedTest_on_support_eq_prob]
  congr 1
  funext w
  exact restore_guarded_seed_union n a F G w

/-- For v≥1 shared labels and at most 2v−1 shared edges, the cell has a relative
    second-moment loss at least a factor 1/(np). -/
theorem restore_diamond_overlap_scalar (N p : ℝ) (hN : 0<N) (hp : 0<p)
    (hD : 1≤N*p^2) (v : ℕ) (hv : 1≤v) (hv4 : v≤4) :
    N^(8-v)*p^(10-(2*v-1)) ≤ (N^4*p^5)^2/(N*p) := by
  have he : (N^(8-v)*p^(10-(2*v-1)))*(N*p)*(N*p^2)^(v-1) = (N^4*p^5)^2 := by
    interval_cases v <;> norm_num <;> ring
  have hg : 1≤(N*p^2)^(v-1) := one_le_pow₀ hD
  have hPos : 0 ≤ (N^(8-v)*p^(10-(2*v-1)))*(N*p) := by positivity
  have hPay := mul_le_mul_of_nonneg_left hg hPos
  rw [mul_one,he] at hPay
  exact (le_div_iff₀ (mul_pos hN hp)).mpr hPay

abbrev RestoreDiamondOverlap := @ExactPositiveOverlapChart (Fin 4) (Fin 4)

set_option maxHeartbeats 1000000 in
theorem restore_diamond_m2_from_guarded_spread (n : ℕ) (a : ℝ) (hn : 12≤n)
    (ε : ℝ) (hε : 0≤ε) (hu : ε≤1)
    (hUpper : ∀ F : Finset Edge,F.card≤10 →
      prob (restorePrefixLaw n) (restoreGuardedSeed n a F)≤(1+ε)*(t4CutP n)^F.card)
    (hLower : ∀ F : Finset Edge,F.card=5 → (∀ e∈F,e∈physicalCompleteGraph n) →
      (1-ε)*(t4CutP n)^5 ≤ prob (restorePrefixLaw n) (restoreGuardedSeed n a F)) :
    letI : Fintype RestoreDiamondOverlap := Fintype.ofFinite _
    finiteWeightedMean (restoreOutcomeWeight (restorePrefixLaw n))
      (fun w=>(restoreGuardedDiamondCount n a w.val/((n:ℝ)^4*(t4CutP n)^5)-1)^2) ≤
      3*ε+32/(n:ℝ)+ (Fintype.card RestoreDiamondOverlap:ℝ)*2/((n:ℝ)*t4CutP n) := by
  classical
  letI : Fintype RestoreDiamondOverlap := Fintype.ofFinite _
  let N := (n:ℝ)
  let p := t4CutP n
  let A := N^4*p^5
  let Q := restorePrefixLaw n
  let ok (f : Fin 4 ↪ Fin n) : Q.outcomes → Bool :=
    restoreGuardedSeed n a (restoreDiamondSeed f) ∘ Subtype.val
  let ov (f g : Fin 4 ↪ Fin n) := decide (exactPositiveOverlapChart f g).1.Nonempty
  let C := (Fintype.card RestoreDiamondOverlap:ℝ)
  have hN : 0<N := by dsimp [N]; exact_mod_cast (show 0<n by omega)
  obtain ⟨hFloor,hp,hp1⟩ := restore_cut_fraction_bounds n hn
  have hp' : 0<p := hp
  have hA : 0<A := by dsimp [A]; positivity
  have hD : 1≤N*p^2 := by
    have hs : 0<Real.sqrt N := Real.sqrt_pos.mpr hN
    have hpS : 1 ≤ p*Real.sqrt N := (div_le_iff₀ hs).mp hFloor
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) hpS 2
    rw [one_pow,mul_pow,Real.sq_sqrt hN.le,mul_comm] at hh
    exact hh
  have hcUp : (Fintype.card (Fin 4 ↪ Fin n):ℝ) ≤ N^4 := by
    rw [Fintype.card_embedding_eq]
    simp only [Fintype.card_fin]
    dsimp only [N]
    exact_mod_cast Nat.descFactorial_le_pow n 4
  have hcLo : (1-16/N)*N^4 ≤ (Fintype.card (Fin 4 ↪ Fin n):ℝ) := by
    apply (le_div_iff₀ (pow_pos hN _)).mp
    rw [Fintype.card_embedding_eq]
    simp only [Fintype.card_fin]
    simpa [N, show (4:ℝ)^2 = 16 by norm_num] using positiveEmbedding_card_lower_rel n 4 (show 0<n by omega) (show 4≤n by omega)
  have hm : A*(1-(ε+16/N)) ≤ ∑ f,weightedTest (restoreOutcomeWeight Q) (ok f) := by
    have ho (f : Fin 4 ↪ Fin n) : (1-ε)*p^5≤weightedTest (restoreOutcomeWeight Q) (ok f) := by
      rw [restore_weightedTest_on_support_eq_prob]
      exact hLower _ (restore_diamond_seed_card f) (restore_diamond_seed_complete f)
    calc
      _ ≤ ((1-16/N)*N^4)*((1-ε)*p^5) := by
        have h0 : 0≤ A*(16/N*ε) := by positivity
        dsimp only [A] at h0 ⊢
        nlinarith only [h0]
      _ ≤ (Fintype.card (Fin 4 ↪ Fin n):ℝ)*((1-ε)*p^5) :=
        mul_le_mul_of_nonneg_right hcLo (mul_nonneg (by linarith) (pow_nonneg hp'.le _))
      _ ≤ _ := by simpa [nsmul_eq_mul] using
        (sum_le_sum (s:=(univ : Finset (Fin 4 ↪ Fin n))) (fun f _=>ho f))
  have hTwo (f g : Fin 4 ↪ Fin n) (hZ : ov f g=false) :
      weightedTest (restoreOutcomeWeight Q) (fun w=>ok f w && ok g w)≤(1+ε)*p^10 := by
    have hDis : ¬(exactPositiveOverlapChart f g).1.Nonempty := of_decide_eq_false hZ
    have hC := restore_diamond_disjoint_card f g hDis
    change weightedTest (restoreOutcomeWeight (restorePrefixLaw n))
      ((fun w => restoreGuardedSeed n a (restoreDiamondSeed f) w &&
        restoreGuardedSeed n a (restoreDiamondSeed g) w) ∘ Subtype.val) ≤ (1+ε)*p^10
    rw [restore_weightedTest_and_eq_union]
    simpa only [p, hC] using
      hUpper (restoreDiamondSeed f ∪ restoreDiamondSeed g) (by rw [hC])
  let W (q : (Fin 4 ↪ Fin n)×(Fin 4 ↪ Fin n)) :=
    weightedTest (restoreOutcomeWeight Q) (fun w=>ok q.1 w && ok q.2 w)
  have hW : ∀ q,0≤W q := by
    intro q
    unfold W weightedTest
    exact sum_nonneg (fun w _=>by split; exact Q.weight_nonneg w.val w.property; exact le_rfl)
  let B (c : RestoreDiamondOverlap) := 2*p^(10-(2*c.1.card-1))
  have hCells (c : RestoreDiamondOverlap) (d : ExactPositiveOverlapCell (V:=Fin n) c)
      (hC : c.1.Nonempty) : W d.1.1≤B c := by
    let f := d.1.1.1
    let g := d.1.1.2
    let S := restoreDiamondSeed f∪restoreDiamondSeed g
    have hUp : S.card≤10 := by
      have h := card_union_le (restoreDiamondSeed f) (restoreDiamondSeed g)
      rw [restore_diamond_seed_card,restore_diamond_seed_card] at h
      exact h
    have hInt : (restoreDiamondSeed f ∩ restoreDiamondSeed g).card ≤ 2*c.1.card-1 :=
      restore_diamond_overlap_bound c d hC
    have hUI := card_union_add_card_inter (restoreDiamondSeed f) (restoreDiamondSeed g)
    rw [restore_diamond_seed_card,restore_diamond_seed_card] at hUI
    have hLo : 10-(2*c.1.card-1)≤S.card := by
      dsimp only [S]
      omega
    change weightedTest (restoreOutcomeWeight (restorePrefixLaw n))
      ((fun w => restoreGuardedSeed n a (restoreDiamondSeed f) w &&
        restoreGuardedSeed n a (restoreDiamondSeed g) w) ∘ Subtype.val) ≤ B c
    rw [restore_weightedTest_and_eq_union]
    refine (hUpper S hUp).trans ?_
    exact mul_le_mul (by linarith) (pow_le_pow_of_le_one hp'.le hp1 hLo) (pow_nonneg hp'.le _) (by norm_num)
  have hP (c : RestoreDiamondOverlap) : 0≤B c := by unfold B; positivity
  have hOver : (∑ f,∑ g,if ov f g then weightedTest (restoreOutcomeWeight Q) (fun w=>ok f w && ok g w) else 0) ≤
      C*(2*(A^2/(N*p))) := by
    have h := exactPositiveOverlapCell_weight_sum W hW B hP hCells
    simp only [Fintype.sum_prod_type, W,ov,decide_eq_true_eq,Fintype.card_fin,Nat.cast_pow] at h
    simp only [ov,decide_eq_true_eq]
    refine h.trans ?_
    rw [show C*(2*(A^2/(N*p))) = ∑ _c : RestoreDiamondOverlap,2*(A^2/(N*p)) by simp [C,nsmul_eq_mul]]
    apply sum_le_sum
    intro c _
    by_cases hc : c.1.Nonempty
    · simp only [if_pos hc,B]
      have hv := Finset.Nonempty.card_pos hc
      have h4 : c.1.card≤4 := (card_le_univ c.1).trans_eq (Fintype.card_fin 4)
      have hs := restore_diamond_overlap_scalar N p hN hp' hD c.1.card hv h4
      calc
        _ = 2*(N^(8-c.1.card)*p^(10-(2*c.1.card-1))) :=
          mul_left_comm (N^(8-c.1.card)) 2 (p^(10-(2*c.1.card-1)))
        _ ≤ _ := mul_le_mul_of_nonneg_left hs (by norm_num)
    · simp only [if_neg hc]
      positivity
  have hL := literalPositiveCount_normalized_L2_bound (restoreOutcomeWeight Q) (restore_outcome_weight_total Q) ok ov
    A 1 (ε+16/N) ((1+ε)*p^10) (C*(2*(A^2/(N*p)))) hA (by norm_num) (by positivity) hm hTwo hOver
  have hGlobal : (Fintype.card (Fin 4 ↪ Fin n):ℝ)^2*((1+ε)*p^10) ≤ (1+ε)*A^2 := by
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hcUp 2)
      (by positivity : 0≤(1+ε)*p^10)).trans_eq ?_
    unfold A
    ring
  have hLe := div_le_div_of_nonneg_right (add_le_add_right hGlobal (C*(2*(A^2/(N*p))))) (sq_nonneg A)
  refine hL.trans (by
    refine (sub_le_sub_right hLe _ |> fun h=>add_le_add_right h _).trans_eq ?_
    field_simp [hA.ne',hN.ne',hp'.ne']
    ring)

end
end JSP960.TrueFourCycle
