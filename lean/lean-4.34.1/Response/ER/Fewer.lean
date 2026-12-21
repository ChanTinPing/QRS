module

public import Response.ER.Amplify
public import Response.ER.Optimal
@[expose] public section
open Real Finset Filter
open scoped Topology
noncomputable section
namespace Response.ER.Delay

theorem slack (K c : ℝ) (hc : 0 < c) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ K*(2*ε)^((3:ℝ)/83) ≤ c := by
  have ht : Tendsto (fun x : ℝ => K*(2*x)^((3:ℝ)/83)) (𝓝[>] 0) (𝓝 0) := by
    have hh : Continuous (fun x : ℝ => K*(2*x)^((3:ℝ)/83)) := by fun_prop (disch := norm_num)
    simpa [Real.zero_rpow (by norm_num : (3:ℝ)/83 ≠ 0)] using
      (hh.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto
  obtain ⟨ε,hε,he,h⟩ := ((eventually_mem_nhdsWithin (s := Set.Ioi (0:ℝ)) (a := 0)).and
    ((eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)).and
      (ht.eventually (gt_mem_nhds hc)))).exists
  exact ⟨ε,hε,le_of_lt he,le_of_lt h⟩

/-- Independent endpoint success at one density implies loopless success at
any lower density separated by a fixed positive gap. -/
theorem fewer (B γ η : ℝ) (hb : 0 < B) (hg : 0 < γ) (hη : 0 < η) :
    ∃ ε δ N : ℝ, 0 < ε ∧ 0 < δ ∧ ∀ (V C : Type) [Fintype V] [DecidableEq V] [Nontrivial V]
      [Fintype C] [DecidableEq C], 3 ≤ Fintype.card C → N ≤ Fintype.card V →
      ∀ {a b r : ℕ}, (b:ℝ) ≤ B*Fintype.card V → γ*Fintype.card V ≤ (b:ℝ)-a →
      (r:ℝ) ≤ ε*Fintype.card V → exp (-(δ*Fintype.card V)) ≤ H (raw V) (win C r) b ∅ →
      1-η ≤ H (draw V) (win C 0) a ∅ := by
  obtain ⟨K,hk,ht⟩ := transfer B
  obtain ⟨ε,he,he1,heK⟩ := slack K (γ*η/2) (by positivity)
  obtain ⟨δ,hd,ha⟩ := amplify B ε hb he
  refine ⟨ε/4,δ,max (1/ε) ((B-log (η/2))/δ),by positivity,hd,?_⟩
  intro V C _ _ _ _ _ hc hN a b r hB hgap hr hq
  let n := (Fintype.card V:ℝ)
  have hn : 0 < n := by unfold n; positivity
  let j := ⌈ε*n⌉₊
  have hj : ε*n ≤ (j:ℝ) := Nat.le_ceil _
  have hjn : j ≤ Fintype.card V := Nat.ceil_le.mpr (mul_le_of_le_one_left hn.le he1)
  have hnje : 1 ≤ ε*n := by
    rw [mul_comm]
    exact (div_le_iff₀ he).mp (le_trans (le_max_left _ _) hN)
  have hj' : (j:ℝ)/n ≤ 2*ε := by
    rw [div_le_iff₀ hn]
    have h : (j:ℝ) < ε*n+1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hex : exp (B-δ*n) ≤ η/2 := by
    have h : (B-log (η/2))/δ ≤ n := le_trans (le_max_right _ _) hN
    exact (Real.le_log_iff_exp_le (by positivity)).mp (by linarith [(div_le_iff₀ hd).mp h])
  have hfail := (ha V C hB (show (r:ℝ) ≤ ε*Fintype.card V/4 by linarith) hj hq).trans hex
  have heq : H (draw V) (win C j) b ∅ = 1 - H (draw V) (lost C j) b ∅ := by
    have h1 : ((draw V).L ^ b) (1 : Graph V → ℝ) = 1 := by
      simpa using total (draw V) 0 b
    simp only [H,win,map_sub,h1,Pi.sub_apply,Pi.one_apply]
  have hpos := mul_pos hg hn
  change γ*n ≤ (b:ℝ)-a at hgap
  have hab : a ≤ b := by exact_mod_cast (show (a:ℝ) ≤ b by linarith)
  have hh := ht V C hc hab hB hjn
  rw [heq] at hh
  have he' := (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) hj' (by norm_num : (0:ℝ) ≤ 3/83)) hk.le).trans heK
  have hk' : K*n*((j:ℝ)/n)^((3:ℝ)/83) ≤ ((b:ℝ)-a)*(η/2) := by
    linarith only [mul_le_mul_of_nonneg_left he' hn.le,mul_le_mul_of_nonneg_right hgap hη.le]
  have hd' := le_of_mul_le_mul_left (hh.trans hk') (by linarith : 0 < (b:ℝ)-a)
  linarith only [hfail,hd']
end Response.ER.Delay
