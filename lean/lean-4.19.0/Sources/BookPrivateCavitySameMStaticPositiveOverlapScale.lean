module


public import BookPrivateCavitySameMStaticPositiveOverlapCells
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators Topology

theorem positiveOverlap_scale (n : ℝ) (hn : 1≤n) (v e t δ : ℕ)
    (hv : 2*(v:ℝ)=(e:ℝ)+10) (ht : 1≤t) (hδ : δ≤1)
    (htv : t≤v) (he : 2*(t-1)+δ≤e) :
    (n:ℝ)^(v-t)*(1/Real.sqrt n)^(e-2*(t-1)-δ)/(n^5)≤n^(-1/2:ℝ) := by
  have hn₀ : 0<n := by linarith
  have hT : (1:ℝ)≤t := by exact_mod_cast ht
  have hDelta : (δ:ℝ)≤1 := by exact_mod_cast hδ
  have he₁ : 2*(t-1)≤e := by omega
  have he₂ : δ≤e-2*(t-1) := by omega
  have hIndex : ((v-t:ℕ):ℝ) - (1/2:ℝ)*((e-2*(t-1)-δ:ℕ):ℝ)-5 ≤ -1/2 := by
    push_cast [Nat.cast_sub htv,Nat.cast_sub he₂,Nat.cast_sub he₁,Nat.cast_sub ht]
    linarith
  rw [one_div,Real.sqrt_eq_rpow,←Real.rpow_neg hn₀.le]
  rw [←show n^((v-t:ℕ):ℝ)=n^(v-t) by rw [Real.rpow_natCast],
    ←show (n^(-(1/2:ℝ)))^((e-2*(t-1)-δ:ℕ):ℝ)=(n^(-(1/2:ℝ)))^(e-2*(t-1)-δ) by rw [Real.rpow_natCast],
    ←show n^(5:ℝ)=n^5 by rw [←show ((5:ℕ):ℝ)=5 by norm_num,Real.rpow_natCast],←Real.rpow_mul hn₀.le,←Real.rpow_add hn₀,←Real.rpow_sub hn₀]
  apply Real.rpow_le_rpow_of_exponent_le hn
  linarith

end JSP960.BookPrivateCavity.SameM

