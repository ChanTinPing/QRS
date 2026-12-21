module

public import Response.Regular.DotOutsideBudget
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.SpecificLimits.Basic
@[expose] public section

/-! The finite response estimate decays exponentially at every fixed degree
with strictly negative hard occupancy rate. -/

open Finset Filter Real Response.ER
open scoped Topology
noncomputable section
namespace Response.Regular.DotOuter

def upperNumerator (z a γ δ : ℝ) (n d T r : ℕ) : ℝ :=
  (1+1/(2*a^γ*((r:ℝ)-1)))^T *
     (z^((n:ℝ)*γ)/(a^γ)^(n*d-T) +
       (T:ℝ)*exp ((T:ℝ)*(δ/2)^2/2-(δ/2)*(((n*d:ℕ):ℝ)-r-T+1)))

theorem effective_decay {z a q : ℝ} (hz : 0 < z) (ha : 0 < a) (ha1 : a ≤ 1)
    (hq : 0 < q) (hq1 : q ≤ 1) {d : ℕ} (hd : 0 < d)
    (hneg : log z - (d:ℝ)/2*log q < 0) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1/2 ∧ ∃ m : ℕ, 
      ∃ C c₁ c₂ : ℝ, 0 < C ∧ 0 < c₁ ∧ 0 < c₂ ∧
        ∀ᶠ n : ℕ in atTop,
          let N := n*d
          let T := ⌊(1-δ)*(N:ℝ)⌋₊
          let r := ⌊δ*(N:ℝ)/2⌋₊
          T ≤ N ∧ 2 ≤ r ∧
          upperNumerator z a (alpha m) δ n d T r /
              fullPrice N T (q^(alpha m)) ≤
            C*(exp (-c₁*n)+(n:ℝ)*(d:ℝ)*exp (-c₂*n)) := by
  obtain ⟨δ,hδ,hδ1,m,rate,tilt,price⟩ := choose_reserve_and_power hq hneg
  let γ := alpha m
  let b := q^γ
  let g := a^γ
  let M := dummyWeight q γ
  let C := 2*exp (2/(g*δ))*exp (-γ*log a)
  let c₁ := -γ*reserveRate z a q d δ γ
  let c₂ := δ^2*d/16
  have gpos : 0 < g := rpow_pos_of_pos ha _
  have hγ : 0 < γ := alpha_pos m
  have bpos : 0 < b := rpow_pos_of_pos hq _
  have bsmall : b ≤ 1 := rpow_le_one hq.le hq1 hγ.le
  have Mpos : 0 < M := by unfold M dummyWeight; positivity
  have hM : M ≤ 1 := by unfold M dummyWeight; change (1+b)/2≤1; linarith
  have Mlog : log M ≤ 0 := log_nonpos Mpos.le hM
  have alog : log a ≤ 0 := log_nonpos ha.le ha1
  have dpos : (0:ℝ) < d := by exact_mod_cast hd
  have Cpos : 0 < C := by unfold C; positivity
  have c1pos : 0 < c₁ := by
    unfold c₁
    exact mul_pos_of_neg_of_neg (neg_neg_of_pos hγ) rate
  have c2pos : 0 < c₂ := by unfold c₂; positivity
  refine ⟨δ,hδ,hδ1,m,C,c₁,c₂,Cpos,c1pos,c2pos,?_⟩
  have ht0 : 0 ≤ 1-δ := by linarith
  have nLarge : Tendsto (fun n : ℕ => (n:ℝ)*(d:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const dpos
  filter_upwards [nLarge.eventually (eventually_ge_atTop (max (8/δ) (4/δ^2)))] with n big
  let N := n*d
  let T := ⌊(1-δ)*(N:ℝ)⌋₊
  let r := ⌊δ*(N:ℝ)/2⌋₊
  have wide : (8:ℝ)/δ ≤ N := by simpa [N,Nat.cast_mul] using (le_max_left _ _).trans big
  have long : (4:ℝ)/δ^2 ≤ N := by simpa [N,Nat.cast_mul] using (le_max_right _ _).trans big
  have w : 8 ≤ δ*(N:ℝ) := by simpa [mul_comm] using (div_le_iff₀ hδ).mp wide
  have ell : 4 ≤ δ^2*(N:ℝ) := by simpa [mul_comm] using (div_le_iff₀ (sq_pos_of_pos hδ)).mp long
  have hn : 0 < (N:ℝ) := (div_pos (by norm_num : (0:ℝ)<8) hδ).trans_le wide
  have tTop : (T:ℝ) ≤ (1-δ)*(N:ℝ) := Nat.floor_le (mul_nonneg ht0 hn.le)
  have tBot : (1-δ)*(N:ℝ)-1 ≤ T := by linarith [Nat.lt_floor_add_one ((1-δ)*(N:ℝ))]
  have rTop : (r:ℝ) ≤ δ*(N:ℝ)/2 := Nat.floor_le (by positivity)
  have rBot : δ*(N:ℝ)/2-1 ≤ r := by linarith [Nat.lt_floor_add_one (δ*(N:ℝ)/2)]
  have rt : (2:ℝ) ≤ r := by linarith
  have tN : (T:ℝ) ≤ N := tTop.trans (by nlinarith [mul_nonneg hδ.le hn.le])
  have Tn : T ≤ N := by exact_mod_cast tN
  have r2 : 2 ≤ r := by exact_mod_cast rt
  change T ≤ N ∧ 2 ≤ r ∧ _
  refine ⟨Tn,r2,?_⟩
  have den : M^T/2 ≤ fullPrice N T b := by
    have f := fullPrice_lower N T bpos bsmall hδ.le
    have e := retained_tape_tail_exponent hδ tTop (Nat.cast_nonneg T) hn.le tilt.le
    have hExp : exp ((T:ℝ)*(2*(1/(1+b))-1)+(T:ℝ)*δ^2/2-δ*((N:ℝ)-T)) ≤ 1/2 := by
      refine (exp_le_exp.mpr (e.trans (show -δ^2*(N:ℝ)/4≤(-1:ℝ) by linarith))).trans ?_
      rw [exp_neg,inv_le_comm₀ (exp_pos _) (by norm_num : (0:ℝ)<1/2)]
      norm_num
      linarith [add_one_le_exp (1:ℝ)]
    have hd' : M^T/2 ≤ M^T*(1-exp ((T:ℝ)*(2*(1/(1+b))-1)+(T:ℝ)*δ^2/2-δ*((N:ℝ)-T))) := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg Mpos.le _)
    exact hd'.trans f
  have growth := reserve_mult_bound hδ gpos hn tN (show δ*(N:ℝ)/4≤(r:ℝ)-1 by linarith)
  have Tlog : -(T:ℝ)*log M ≤ δ^2*(N:ℝ)/16 := by
    have ft := mul_le_mul_of_nonneg_left price.le (Nat.cast_nonneg T)
    have nt := mul_le_mul_of_nonneg_right tN (show 0≤δ^2/16 by positivity)
    nlinarith only [ft,nt]
  let A := z^((n:ℝ)*γ)/g^(N-T)
  let B := (T:ℝ)*exp ((T:ℝ)*(δ/2)^2/2-(δ/2)*((N:ℝ)-r-T+1))
  have Ann : 0 ≤ A := by unfold A; positivity
  have Bnn : 0 ≤ B := by unfold B; positivity
  have Aa : A/M^T ≤ exp (-c₁*(n:ℝ)-γ*log a) := by
    have h := hard_occupancy_rate_bound hz ha hq hγ alog Mlog (n:=n) (d:=d) (T:=T) Tn
      (by simpa [N,Nat.cast_mul] using tTop) (by simpa [N,Nat.cast_mul] using tBot)
    have eq : γ*(n:ℝ)*reserveRate z a q d δ γ = -c₁*(n:ℝ) := by unfold c₁; ring
    rw [eq] at h
    exact h
  have Ba : B/M^T ≤ (N:ℝ)*exp (-c₂*n) := by
    have E := spare_socket_tail_exponent hδ tTop rTop hn.le
    have powM : M^T = exp ((T:ℝ)*log M) := by rw [exp_natCast_mul,exp_log Mpos]
    unfold B
    rw [powM,mul_div_assoc,←exp_sub]
    refine (mul_le_mul_of_nonneg_right tN (exp_pos _).le).trans ?_
    apply mul_le_mul_of_nonneg_left _ hn.le
    apply exp_le_exp.mpr
    unfold c₂
    push_cast [N] at E Tlog ⊢
    nlinarith only [E,Tlog]
  have Cbound : 1 ≤ exp (-γ*log a) := by
    rw [←exp_zero]
    exact exp_le_exp.mpr (by nlinarith [mul_nonpos_of_nonneg_of_nonpos hγ.le alog])
  have dpos' : 0 < M^T/2 := by positivity
  have denPos := dpos'.trans_le den
  change (1+1/(2*g*((r:ℝ)-1)))^T*(A+B) / fullPrice N T b ≤ _
  calc
    _ ≤ exp (2/(g*δ))*(A+B)/fullPrice N T b := by
      apply div_le_div_of_nonneg_right _ denPos.le
      exact mul_le_mul_of_nonneg_right growth (add_nonneg Ann Bnn)
    _ ≤ exp (2/(g*δ))*(A+B)/(M^T/2) :=
      div_le_div_of_nonneg_left (by positivity) dpos' den
    _ = 2*exp (2/(g*δ))*(A/M^T+B/M^T) := by ring
    _ ≤ _ := by
      have AS := Aa
      rw [sub_eq_add_neg,exp_add,show -(γ*log a) = -γ*log a by ring] at AS
      have BS := Ba.trans (by
        exact le_mul_of_one_le_right (by positivity) Cbound)
      unfold C
      push_cast [N] at BS
      calc
        _ ≤ 2*exp (2/(g*δ)) *
          (exp (-c₁*(n:ℝ))*exp (-γ*log a) +
            ((n:ℝ)*(d:ℝ)*exp (-c₂*(n:ℝ)))*exp (-γ*log a)) :=
           mul_le_mul_of_nonneg_left (add_le_add AS BS) (by positivity)
        _ = _ := by ring

#print axioms effective_decay
end Response.Regular.DotOuter

