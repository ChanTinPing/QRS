module

public import Response.ER.Simple
@[expose] public section
open Real Finset
noncomputable section
namespace Response.ER
variable {n k : ℕ}

theorem ordered_sum {R : Type} [AddCommMonoid R] (f : Fin n → Fin n → R)
    (hs : ∀ i j, f i j = f j i) :
    ∑ i, ∑ j, f i j = ∑ i, f i i + ∑ e ∈ pairs n, (f e.1 e.2 + f e.1 e.2) := by
  have he (i j : Fin n) : f i j = (if i = j then f i i else 0) +
      (if i < j then f i j else 0) + (if j < i then f j i else 0) := by
    rcases lt_trichotomy i j with h|h|h
    · simp [h,h.ne,h.not_gt]
    · simp [h]
    · simp [h,h.ne',h.not_gt,hs i j]
  conv_lhs =>
    arg 2
    ext i
    arg 2
    ext j
    rw [he]
  have e : (∑ i, ∑ j, if i < j then f i j else 0) = ∑ e ∈ pairs n, f e.1 e.2 := by
    rw [pairs,sum_filter,Fintype.sum_prod_type]
  simp only [sum_add_distrib,sum_ite_eq,mem_univ,ite_true,e]
  rw [sum_comm (f := fun i j => if j < i then f j i else 0),e,add_assoc]

theorem act_eq {V : Type} {i j v w : V}
    (h : ∀ σ : V → Fin k, σ i ≠ σ j ↔ σ v ≠ σ w) :
    act (edgeTrial k i j) = act (edgeTrial k v w) := by
  have e : edgeTrial k i j = edgeTrial k v w := by
    have he : (fun (_ : Unit) (σ : V → Fin k) => σ i ≠ σ j) =
        fun _ σ => σ v ≠ σ w := by funext a σ; exact propext (h σ)
    unfold edgeTrial
    rw [he]
  rw [e]

def uniform (n : ℕ) (_ : Fin n) : ℝ := 1/n

theorem uniform_total (hn : 0 < n) : ∑ i, uniform n i = 1 := by
  have ht : 0 < (n:ℝ) := by exact_mod_cast hn
  simp [uniform,ht.ne']

theorem ordered_rates (z : Fin n) (d : ℝ) (k : ℕ) :
    ((n:ℝ)*d/2) • edgeAction k (uniform n) =
      (d/2) • act (edgeTrial k z z) + ∑ e ∈ pairs n, (d/n) • site k e := by
  have hn : (0:ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt z.isLt)
  let g := fun i j : Fin n => (d/(2*n)) • act (edgeTrial k i j)
  have he : ((n:ℝ)*d/2) • edgeAction k (uniform n) = ∑ i, ∑ j, g i j := by
    simp only [edgeAction,uniform,Finset.smul_sum,smul_smul,g]
    have h : (n:ℝ)*d/2 * (1/n * (1/n)) = d/(2*n) := by field_simp
    rw [h]
  have hs (i j : Fin n) : g i j = g j i := by
    unfold g
    rw [act_eq (i := i) (j := j) (v := j) (w := i) (k := k) (fun _ => ne_comm)]
  rw [he,ordered_sum g hs]
  congr 1
  · have h (i : Fin n) : g i i = g z z := by
      unfold g
      rw [act_eq (i := i) (j := i) (v := z) (w := z) (k := k) (fun _ => by simp)]
    simp_rw [h]
    rw [sum_const,card_univ,Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℝ]
    unfold g
    rw [smul_smul,show (n:ℝ)*(d/(2*n))=d/2 by field_simp]
  · apply sum_congr rfl
    intro e _
    unfold site g
    rw [← add_smul,show d/(2*n)+d/(2*n)=d/n by ring]

theorem total_rates (hn : 0 < n) (d : ℝ) :
    (n:ℝ)*d/2 = d/2 + ∑ _e ∈ pairs n, d/n := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h := ordered_sum (fun _ _ : Fin n => d/(2*n)) (fun _ _ => rfl)
  rw [show d/(2*n)+d/(2*n)=d/n by ring] at h
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h ⊢
  rw [show (n:ℝ)*(d/(2*n))=d/2 by field_simp] at h
  linarith


theorem graph_flow (hn : 0 < n) {d : ℝ} (hd : 0 ≤ d) (k m : ℕ) :
    flow (n*d/2) (edgeAction k (uniform n)) (payoff (Fin n) k m) (initial univ) =
      exp (-(d/2)) * coin (pairs n) (1-exp (-(d/n))) (good k) := by
  classical
  let z : Fin n := ⟨0,hn⟩
  have ht : 0 ≤ d/n := by positivity
  have he : flow (n*d/2) (edgeAction k (uniform n)) =
      flow (d/2) (act (edgeTrial k z z)) *
        together (pairs n) (fun _ => d/n) (site k) := by
    change evolve ((n:ℝ)*d/2) (((n:ℝ)*d/2) • edgeAction k (uniform n)) = _
    rw [ordered_rates z, total_rates hn d]
    exact together_add _ _ _ _ (fun _ _ => act_comm _ _)
  have h0 : legal k (∅ : Edges n) = univ := by ext; simp [mem_legal]
  have hloop (b : Edges n) : good k ({(z,z)} ∪ b) = 0 := by
    have h : ¬ proper k ({(z,z)} ∪ b) := by
      rintro ⟨σ,hσ⟩
      exact hσ (z,z) (by simp) rfl
    simp only [good,h,ite_false]
  rw [he,mul_apply_eq_comp,edge_coin _ _ _ _ (by positivity : 0 ≤ d/2),← h0,
    ← legal_insert k (∅ : Edges n) (z,z),simple_coins _ _ _ ht,simple_coins _ _ _ ht]
  simp only [insert_empty_eq,hloop,empty_union]
  simp [coin]

theorem graph_bound (hn : 0 < n) {d : ℝ} (hd : 0 ≤ d) (k m : ℕ) :
    exp (-(d/2)) * colorProb k n d ≤
      flow (n*d/2) (edgeAction k (uniform n)) (payoff (Fin n) k m) (initial univ) := by
  rw [graph_flow hn hd,color_coin]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  apply coin_anti _ _ (min_le_left _ _) _ (good_anti k n)
  · exact sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  · exact le_min (sub_le_self _ (exp_pos _).le)
      (le_max_of_le_right (by linarith [add_one_le_exp (-(d/n))]))

end Response.ER
