module

public import Response.ERLower.LowScoreMean
public import Response.ERLower.LowMoments
public import Response.ERLower.RareTail
public import Response.ERLower.LowNumerator
@[expose] public section

/-! How a sufficiently large score certifies posterior validity, and
how absence of *every* substantial local defect forces the maximal
score. The threshold is chosen before the iid letters are read. -/
open Finset Real Response.ER Response.ER.Probe
open scoped Classical BigOperators
noncomputable section
namespace Response.ERLower
open Response.ER.Channel
variable {k n : ℕ}

theorem score_to_absence (T : ℝ) (p : Fin n → Letter k) (a : Fin k) :
    missedScore T p a*exp (-T-1) ≤ Channel.A (List.ofFn p) a := by
  by_cases hp : ∀ i,(p i).p a ≤ 1/2
  · let z := ∑ i,lossAtom ((p i).p a)
    have hpos (i : Fin n) : 0 < 1-(p i).p a := by linarith [hp i]
    have he : Channel.A (List.ofFn p) a = exp (-z) := by
      simp only [A_prod,List.map_ofFn,List.prod_ofFn,Function.comp_apply]
      rw [← exp_log (prod_pos (fun i _ => hpos i)),Real.log_prod (fun i _ => (hpos i).ne')]
      simp [z,lossAtom]
    rw [he,missedScore,ite_eq_left hp]
    change clip (T+1-z)*exp (-T-1) ≤ _
    by_cases h : T+1 ≤ z
    · have hm : T+1-z ≤ 0 := by linarith
      have hn : min 1 (T+1-z) ≤ 0 := (min_le_right _ _).trans hm
      simp [clip,max_eq_left hn,(exp_pos (-z)).le]
    · have hh : exp (-T-1) ≤ exp (-z) := exp_le_exp.mpr (by linarith)
      exact (mul_le_of_le_one_left (exp_pos _).le (clip_mem _).2).trans hh
  · rw [missedScore,ite_eq_right hp,zero_mul]
    exact hit_nn _ _

theorem score_to_validity (T b : ℝ) (p : Fin n → Letter k) (hb : 0 ≤ b)
    (hScore : b ≤ readScore T p) :
    b*exp (-T-1)/(1+b*exp (-T-1)) ≤ Channel.Z (List.ofFn p) := by
  have h : readScore T p * exp (-T-1) ≤ missingSum (List.ofFn p) := by
    rw [readScore,sum_mul]
    exact sum_le_sum (fun _ _ => score_to_absence T p _)
  have he := (mul_le_mul_of_nonneg_right hScore (exp_pos _).le).trans h
  apply le_trans _ (Z_missing_lower (List.ofFn p))
  have h0 := mul_nonneg hb (exp_pos (-T-1)).le
  have h1 := h0.trans he
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [he]

theorem saturated_score (T e : ℝ) (p : Fin n → Letter k) (he : 0 ≤ e) (he' : e ≤ 1/2)
    (hBudget : (n:ℝ)*(e+e^2) ≤ T) (hp : ∀ i a,(p i).p a ≤ e) :
    readScore T p = k := by
  have h (a : Fin k) : missedScore T p a = 1 := by
    rw [missedScore,ite_eq_left (fun i => (hp i a).trans he')]
    have hb : (∑ i,lossAtom ((p i).p a)) ≤ T := by
      apply le_trans _ hBudget
      have h (i : Fin n) : lossAtom ((p i).p a) ≤ e+e^2 :=
        (loss_quadratic ((p i).nn a) ((hp i a).trans he')).trans
          (add_le_add (hp i a) (pow_le_pow_left₀ ((p i).nn a) (hp i a) 2))
      have hl := sum_le_sum (s:=univ) (fun i _ => h i)
      simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using hl
    have hh : 1 ≤ T+1-(∑ i,lossAtom ((p i).p a)) := by linarith
    simp only [clip,min_eq_left hh,max_eq_right zero_le_one]
  unfold readScore
  simp [h]

variable {X : Type} [Fintype X]

/-- With a mean score gap and a deterministic saturated-score test, a bad
denominator is proportional to the expected input square defect. -/
theorem low_validity_tail (μ : Probe.Law X) (Q : X → Letter k) (W : X → Letter k)
    {T b R e u : ℝ} (hb : 0 ≤ b) (hb' : b ≤ k) (hR : 0 ≤ R) (he : 0 ≤ e) (he' : e ≤ 1/2)
    (hn : 0 < n) (hu : 0 < u)
    (hMean : b+6+R ≤ avg (iid μ (Fin n)) (fun p => readScore T (Q ∘ p)))
    (hBudget : (n:ℝ)*(e+e^2) ≤ T)
    (hCap : ∀ x a,(W x).p a+u ≤ e) :
    probOf (iid μ (Fin n)) (fun p => Channel.Z (List.ofFn (Q ∘ p)) <
        b*exp (-T-1)/(1+b*exp (-T-1))) ≤
      (n:ℝ)*(avg μ (fun x => normChange (Q x) (W x))/u^2) *
        exp (-(2*R^2)/((n:ℝ)*6^2)) := by
  have hM : probOf (iid μ (Fin n)) (fun p => Channel.Z (List.ofFn (Q ∘ p)) <
        b*exp (-T-1)/(1+b*exp (-T-1))) ≤
      probOf (iid μ (Fin n)) (fun p => readScore T (Q ∘ p)<b) := by
    unfold probOf
    apply Probe.mono
    intro p
    split
    · rename_i h
      have hf : readScore T (Q ∘ p) < b := by
        by_contra! h'
        exact (not_lt_of_ge (score_to_validity T b (Q ∘ p) hb h')) h
      simp [hf]
    · split <;> norm_num
  refine hM.trans ?_
  simpa only [Fintype.card_fin] using
    (rare_witness_lower_tail μ (fun p : Fin n → X => readScore T (Q ∘ p))
      (fun x => normChange (Q x) (W x)) (fun x => sum_nonneg (fun _ _ => sq_nonneg _))
      (sq_pos_of_pos hu) (by norm_num : (0:ℝ)<6) hR
      (by simpa only [Fintype.card_fin] using hn)
      (fun i p q h => readScore_osc T i (Q ∘ p) (Q ∘ q) (fun j hj => congrArg Q (h j hj)))
      hMean (fun p h => by
        by_contra! H
        have Hcap (i : Fin n) (a : Fin k) : (Q (p i)).p a ≤ e := by
          have z : ((Q (p i)).p a-(W (p i)).p a)^2 ≤ normChange (Q (p i)) (W (p i)) :=
            single_le_sum (fun b _ => sq_nonneg ((Q (p i)).p b-(W (p i)).p b)) (mem_univ a)
          have hSq := z.trans_lt (H i)
          have hc := hCap (p i) a
          by_contra! hbad
          nlinarith only [hSq,hc,hbad,
            mul_pos (show 0 < (Q (p i)).p a-(W (p i)).p a-u by linarith)
              (show 0 < (Q (p i)).p a-(W (p i)).p a+u by linarith)]
        rw [saturated_score T e (Q ∘ p) he he' hBudget Hcap] at h
        exact (not_lt_of_ge hb') h))

end Response.ERLower

#print axioms Response.ERLower.low_validity_tail
