module

public import Response.SATSign.FaceHighRelax
@[expose] public section

namespace Response.SATSign
open Finset

noncomputable def priceExpCenter (n : ℕ) (x : ℝ) :=
  ∑ m∈range n,x^m/(m.factorial:ℝ)

noncomputable def priceExpError (n : ℕ) (x : ℝ) :=
  |x|^n*((n+1:ℕ):ℝ)/((n.factorial:ℝ)*n)

theorem priceExp_bounds {x : ℝ} (hx : |x|≤1) {n : ℕ} (hn : 0<n) :
    priceExpCenter n x-priceExpError n x≤Real.exp x ∧
      Real.exp x≤priceExpCenter n x+priceExpError n x := by
  obtain ⟨h₀,h₁⟩ := abs_le.mp (Real.exp_bound hx hn)
  unfold priceExpCenter priceExpError
  push_cast at h₀ h₁ ⊢
  have he : |x|^n*((n:ℝ)+1)/((n.factorial:ℝ)*n)=
      |x|^n*(((n:ℝ)+1)/((n.factorial:ℝ)*n)) := by ring
  rw [he]
  exact ⟨by linarith,by linarith⟩

theorem pricePsi_floor {x c : ℝ} (hx : 0<x) (hx' : x≤1) {n : ℕ} (hn : 0<n)
    (hc : c*x≤1-priceExpCenter n (-x)-priceExpError n (-x)) : c≤highBluePsi x := by
  have H := (priceExp_bounds (show |-x|≤1 by simpa [abs_of_nonneg hx.le] using hx') hn).2
  unfold highBluePsi
  rw [ite_eq_right hx.ne']
  exact (le_div_iff₀ hx).2 (hc.trans (by linarith))

theorem highBlue_psiTheta_floor {x : ℝ} (hx : x≤458/1000) :
    (802:ℝ)/1000≤highBluePsi x := by
  refine (show (802:ℝ)/1000≤highBluePsi (458/1000) from ?_).trans (highBluePsi_antitone hx)
  apply pricePsi_floor (n:=8) <;> norm_num [priceExpCenter,priceExpError,Finset.sum_range_succ,Nat.factorial]

end Response.SATSign
