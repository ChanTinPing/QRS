module

public import Response.Regular.DotOutsideSchedule
@[expose] public section

/-! Exactly one lower endpoint of the physical interpolation: the
all-real-edge colourability mass for a full pairing times the retained
dummy price. The graph-side interpretation and simplicity are separate. -/

open Finset Real Response.ER
noncomputable section
namespace Response.Regular.DotOuter

variable {N k : ℕ}

theorem edgePrefix_decreasing (σ : SocketPerm N) (E : Ensemble (Fin N) k) (m : ℕ) :
    Antitone (fun e => survival m (edgePrefix σ E e)) := by
  apply antitone_nat_of_succ_le
  intro e
  change survival m (edgeAt σ e (edgePrefix σ E e)) ≤ survival m (edgePrefix σ E e)
  unfold edgeAt
  split
  · exact (edge_le_survival _ _ _ _).2
  · exact le_rfl

theorem prob_edge_lower (hk : 2 ≤ k) (a : UnitInterval) (E : Ensemble (Fin N) k)
    (m : ℕ) {e : ℕ} (fit : 2*e ≤ N) :
    probabilityPay hk a E m (N/2) 0 ≤ probabilityPay hk a E m e 0 := by
  have hn : 2*(N/2)+0 ≤ N := by omega
  have he : 2*e+0 ≤ N := by omega
  have range : e ≤ N/2 := by omega
  unfold probabilityPay totalPay
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro σ _
  simp only [killedPayoff, ite_eq_left hn,ite_eq_left he,stateOf,unaryPrefix]
  exact edgePrefix_decreasing σ E m range

def fullPrice (N T : ℕ) (b : ℝ) : ℝ :=
  ∑ i ∈ (range (T+1)).filter (fun i => 2*i ≤ N), binWeight (1/2) T i*b^(T-i)

theorem mixPay_real_endpoint (hk : 2 ≤ k) (a : UnitInterval) (E : Ensemble (Fin N) k)
    (m T : ℕ) :
    probabilityPay hk a E m (N/2) 0 * fullPrice N T ((Response.ER.q k a.val a.val)^(alpha m)) ≤
      mixPay hk a E m T T := by
  unfold fullPrice mixPay
  rw [Nat.sub_self,pricedBinomial_exact,mul_sum]
  let b := (Response.ER.q k a.val a.val)^(alpha m)
  have hb : 0 ≤ b := rpow_nonneg (q_pos hk a a).le _
  have wnn (i : ℕ) : 0 ≤ binWeight (1/2) T i*b^(T-i) := by unfold binWeight; positivity
  calc
    _ ≤ (∑ i ∈ (range (T+1)).filter (fun i => 2*i ≤ N),
      binWeight (1/2) T i*b^(T-i) * probabilityPay hk a E m i 0) := by
      refine sum_le_sum fun i hi => ?_
      rw [mul_comm (probabilityPay hk a E m (N/2) 0)]
      exact mul_le_mul_of_nonneg_left (prob_edge_lower hk a E m (mem_filter.mp hi).2) (wnn _)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ =>
      mul_nonneg (wnn _) (probabilityPay_unit hk a E m i 0).1

theorem real_endpoint_price (N T : ℕ) {b : ℝ} (hb : 0 < b) :
    fullPrice N T b = ((1+b)/2)^T *
      ∑ i ∈ (range (T+1)).filter (fun i => 2*i ≤ N), binWeight (1/(1+b)) T i :=
  reweight_cap hb T N

#print axioms mixPay_real_endpoint
#print axioms real_endpoint_price
end Response.Regular.DotOuter
