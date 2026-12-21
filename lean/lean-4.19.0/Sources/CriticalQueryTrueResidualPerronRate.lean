module

public import CriticalQueryTrueResidualActualComponentTail
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset FIFO Predictable Reference
noncomputable section

/-- Enlarging the conditional selection hazard to compensate for
the worst deterministic pool loss costs at most half the original
Perron gap, if the pool loss fraction is at most δ/4. -/
theorem residual_rate_enlarge_half_gap (N k s : ℕ) (δ A b : ℝ)
    (hN : 0<N) (hδ : 0≤δ) (hδ1 : δ≤1) (hb : 0≤b)
    (hLoss : (k:ℝ)≤δ*(N:ℝ)/4)
    (hA : ((s:ℝ)/N)*A≤(1-δ)*b) :
    k<N ∧ ((s:ℝ)/(N-k:ℕ))*A≤(1-δ/2)*b := by
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  have hk : k<N := by
    have H := mul_le_mul_of_nonneg_right hδ1 hn.le
    exact_mod_cast (show (k:ℝ)<N by linarith only [hn,H,hLoss])
  have hD : (0:ℝ)<(N-k:ℕ) := by exact_mod_cast (show 0<N-k by omega)
  refine ⟨hk,?_⟩
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hD).mpr
  have H : (s:ℝ)*A≤(1-δ)*b*N := (div_le_iff₀ hn).mp (by rwa [div_mul_eq_mul_div] at hA)
  rw [Nat.cast_sub hk.le]
  apply H.trans
  have hRoom : (N:ℝ)-k≥(1-δ/4)*N := by nlinarith only [hLoss]
  have hM : 0≤1-δ/2 := by linarith only [hδ1]
  have hComp := mul_le_mul_of_nonneg_left hRoom hM
  have hCmp : (1-δ)*N≤(1-δ/2)*((N:ℝ)-k) := by
    apply le_trans _ hComp
    have hquad := mul_nonneg (sq_nonneg δ) hn.le
    have hlin := mul_nonneg hδ hn.le
    nlinarith only [hquad,hlin]
  have hEnd := mul_le_mul_of_nonneg_right hCmp hb
  nlinarith only [hEnd]

variable {V : Type*} [DecidableEq V] [Fintype V]

theorem true_late_component_tail_of_perron_gap
    (G : SimpleGraph V) [DecidableRel G.Adj] (T₀ : CanonicalCursor V)
    (v : V) (hQ : active T₀.state.queue=[v]) (δ : ℝ) (hδ : 0≤δ) (hδ1 : δ≤1)
    (φ : V→ℝ) (hφ : ∀ x,1/2≤φ x∧φ x≤2)
    (hN : 0<T₀.state.unseen.card)
    (n Δ : ℕ) (hOne : 1≤Δ) (hΔ : ∀ x,(neighbors G x).card≤Δ)
    (hLoss : ((n*Δ:ℕ):ℝ)≤δ*(T₀.state.unseen.card:ℝ)/4)
    (hRow : ∀ x,((T₀.quota:ℝ)/T₀.state.unseen.card)*
       (∑ y∈neighbors G x,φ y)≤(1-δ)*φ x) :
    eventProb (pathLaw (trueComponentKernel G T₀) [] n)
      (allAlive (fun o : Arrival (V:=V)=>o≠none) n)≤
        (1+δ/8)*Real.exp (-(δ^2/256*(n:ℝ))) := by
  let p := (T₀.quota:ℝ)/(T₀.state.unseen.card-n*Δ:ℕ)
  have H (x : V) := residual_rate_enlarge_half_gap T₀.state.unseen.card (n*Δ) T₀.quota
    δ (∑ y∈neighbors G x,φ y) (φ x) hN hδ hδ1
    ((by norm_num : (0:ℝ)≤1/2).trans (hφ x).1) hLoss (hRow x)
  exact true_component_single_root_tail G T₀ v hQ p δ (by unfold p; positivity) hδ φ hφ
    (fun x=>(H x).2) n Δ hOne hΔ (H v).1 le_rfl

end
end JSP960.CriticalQuery.FixedSample
