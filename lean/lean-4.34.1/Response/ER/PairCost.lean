module

public import Response.ER.Clash
public import Response.Overlap.Across
public import Response.Overlap.Row
@[expose] public section
open Finset Real Response.Overlap
noncomputable section
namespace Response.ER.Profile
open Probe
variable {C : Type} [Fintype C] {k : ℝ} {p : Probe.Law (C × C)} {X : C → C → ℝ}

def pairingRate (p : Probe.Law (C × C)) := avg p (fun a => log (legalMass p a))

theorem legal_balanced (h : Bistochastic X) (hk : 2 < k)
    (hp : ∀ i j, p.w (i,j) = X i j/k) (a : C × C) :
    legalMass p a = (k-2+X a.1 a.2)/k := by
  have hk' : 0 < k := by linarith
  rcases a with ⟨i,j⟩
  simp only [legalMass,hp,← sum_div,h.row,h.col]
  field_simp
  ring

theorem legal_pos (h : Bistochastic X) (hk : 2 < k)
    (hp : ∀ i j, p.w (i,j) = X i j/k) (a : C × C) : 0 < legalMass p a := by
  rw [legal_balanced h hk hp]
  exact div_pos (by linarith [h.nn a.1 a.2]) (by linarith)

theorem rate_eq (h : Bistochastic X) (hk : 2 < k)
    (hp : ∀ i j, p.w (i,j) = X i j/k) (d : ℝ) :
    d/2 * pairingRate p =
      d * log ((k-1)/k) + (∑ i, bonus k d (X i))/k := by
  have hk' : 0 < k := by linarith
  have hm : 0 < k-1 := by linarith
  have he (a : C × C) : log (legalMass p a) =
      2 * log ((k-1)/k) + log (kernel k (X a.1 a.2)) := by
    have hz : 0 < k-2+X a.1 a.2 := by linarith [h.nn a.1 a.2]
    rw [legal_balanced h hk hp, kernel,log_div hz.ne' hk'.ne',
      log_div hm.ne' hk'.ne',log_div (mul_pos hk' hz).ne' (by positivity),
      log_mul hk'.ne' hz.ne', log_pow]
    push_cast
    ring
  unfold pairingRate
  simp only [he,Probe.add,avg_const]
  rw [avg,Fintype.sum_prod_type]
  simp only [hp,bonus,← mul_sum,div_mul_eq_mul_div,← sum_div]
  ring
end Response.ER.Profile
