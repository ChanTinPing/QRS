module

public import Response.ERLower.PairPortfolio
public import Response.ERLower.PairRecodingLimit
@[expose] public section

/-! A simultaneous good table is unnecessary: all budgets in this
finite handoff are expectations over the original public table. -/
open Finset Real Equiv Response.ER Response.ER.Probe Response.ER.Profile Response.Regular
open scoped Classical BigOperators
noncomputable section
namespace Response.ERLower
open Response.SATGraph
variable {D : Type} [Fintype D] {n m h k r s : ℕ} [Nontrivial (Fin n)]

theorem average_bad_alignment (q : Probe.Law D) (w : D → PairWord (Fin n) m) :
    ((s:ℝ)+1)*avg q (fun d => avg (uniform (PairWord (Fin n) m)) (badAlignment s (w d))) ≤
      (n:ℝ)*avg q (fun d => pairEditRate (w d)) := by
  have hn' : 0<n := by simpa only [Fintype.card_fin] using (Fintype.card_pos (α:=Fin n))
  have hn : (0:ℝ)<n := by exact_mod_cast hn'
  have Hp (d : D) (b : PairWord (Fin n) m) :
      ((s:ℝ)+1)*badAlignment s (w d) b ≤ (n:ℝ)*((pairLoss (w d) b:ℝ)/n) := by
    rw [mul_div_cancel₀ _ hn.ne']
    unfold badAlignment
    split
    · rename_i h
      rw [mul_one]
      exact_mod_cast Nat.succ_le_of_lt h
    · rw [mul_zero]
      positivity
  have hh := Probe.mono q (fun d => Probe.mono (uniform (PairWord (Fin n) m)) (Hp d))
  simp only [Probe.scale] at hh
  exact hh

theorem word_from_public_budget (q : Probe.Law D) (Q : D → Probe.Law (ObservedPairs m h))
    (w : D → PairWord (Fin n) m) {C : ℝ}
    (hcost : avg q (fun d => flatCost (Q d))≤C)
    (hOld : 3/4≤avg q (fun d => avg (Q d) (oldPairPossible k r (w d))))
    (hEdit : 4*(n:ℝ)*avg q (fun d => pairEditRate (w d))≤(s:ℝ)+1) :
    ∃ q' : Probe.Law (PairWord (Fin n) m),
      flatCost q'≤C ∧ 1/2≤avg q' (possible k (r+h+s)) := by
  refine ⟨pairPortfolio q Q w,(pairPortfolio_cost q Q w).trans hcost,?_⟩
  have hB := average_bad_alignment (s:=s) q w
  have hR : avg q (fun d => avg (uniform (PairWord (Fin n) m)) (badAlignment s (w d)))≤1/4 := by
    have H : 0<(s:ℝ)+1 := by positivity
    rw [← mul_le_mul_iff_of_pos_left H]
    linarith only [hB,hEdit]
  linarith only [hOld,hR,pairPortfolio_success (k:=k) (r:=r) (s:=s) q Q w]

end Response.ERLower

#print axioms Response.ERLower.word_from_public_budget
