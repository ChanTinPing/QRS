module

public import BookPrivateCavitySameMStaticMatrixTrace
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators
variable {V : Type*} [DecidableEq V] [Fintype V]

theorem frozenChord_weight_budget (N : V→Finset V) (k : ℕ)
    (d ζ β C T : ℝ) (hd : 0≤d) (hζ : 0≤ζ) (hC : 0≤C) (hT : 0≤T)
    (hβ : d*ζ≤β) (htrace : ((Matrix.trace (frozenAdjMatrix N ^ (k+2)) : ℕ) : ℝ)≤T*d^(k+2))
    (w : V→List V×V→ℝ) (hw : ∀ x q,q∈closedChordWitness N k x → w x q≤C*ζ^(k+1)) :
    (∑ x,∑ q∈closedChordWitness N k x,w x q)≤C*T*d^2*ζ*β^k := by
  have hc : (∑ x,((closedChordWitness N k x).card:ℝ))≤
       ((Matrix.trace (frozenAdjMatrix N ^ (k+2)) : ℕ) : ℝ) := by
    exact_mod_cast frozenChord_count_trace N k
  calc
    _ ≤ ∑ x,∑ _∈closedChordWitness N k x,C*ζ^(k+1) :=
      Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun q hq => hw x q hq
    _ ≤ T*d^(k+2)*(C*ζ^(k+1)) := by
      simp_rw [Finset.sum_const,nsmul_eq_mul,←Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hc.trans htrace) (by positivity)
    _ = C*T*d^2*ζ*(d*ζ)^k := by rw [mul_pow,pow_succ,pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hβ k) (by positivity)

end JSP960.BookPrivateCavity.SameM
