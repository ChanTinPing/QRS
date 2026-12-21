module

public import Response.Regular.MiddleExponent
public import Response.ER.ExtensionPairs
@[expose] public section

open Real Filter Topology Response.ER Response.ER.Profile
noncomputable section
namespace Response.Regular

variable {C : Type} [Fintype C] [DecidableEq C]

def balancedMatrix (k : ℝ) (p : Probe.Law (C × C)) (i j : C) := k * p.w (i,j)

variable {k : ℝ} {p : Probe.Law (C × C)}

omit [DecidableEq C] in
theorem legal_balanced (hk : 0 < k) (b : Overlap.Bistochastic (balancedMatrix k p))
    (a : C × C) :
    legalMass p a = (k-2+balancedMatrix k p a.1 a.2)/k := by
  have r := b.row a.1
  have c := b.col a.2
  unfold balancedMatrix at r c
  rw [← Finset.mul_sum] at r c
  unfold legalMass balancedMatrix
  rw [eq_div_iff hk.ne']
  linarith only [r,c]

omit [DecidableEq C] in
theorem legal_pos (hk : 2 < k) (b : Overlap.Bistochastic (balancedMatrix k p))
    (a : C × C) : 0 < legalMass p a := by
  have h : 0 < k := by linarith
  rw [legal_balanced h b a]
  exact div_pos (by linarith [b.nn a.1 a.2]) h

omit [DecidableEq C] in
theorem legal_rate (hk : 0 < k) (d : ℝ) (b : Overlap.Bistochastic (balancedMatrix k p)) :
    entropy p + d/2 * Probe.avg p (fun a => log (legalMass p a)) =
      ∑ i, ∑ j, cellExponent k d (balancedMatrix k p i j) := by
  unfold entropy Probe.avg
  rw [← Finset.sum_neg_distrib,Finset.mul_sum,← Finset.sum_add_distrib,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  dsimp only
  rw [legal_balanced hk b]
  have e : balancedMatrix k p i j / k = p.w (i,j) := mul_div_cancel_left₀ _ hk.ne'
  unfold cellExponent
  rw [e]
  ring

end Response.Regular
