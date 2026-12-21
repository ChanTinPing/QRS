module

public import Response.Regular.ResidualIsolated
public import Response.Regular.TwinKeep
@[expose] public section

open Finset Real Filter Topology
open Response.Regular.Residual
open scoped Classical
noncomputable section
namespace Response.Regular.Twin

structure Settings (k n j : ℕ) (δ ρ : ℝ) where
  α : ℝ
  τ : ℝ
  L : ℕ
  ap : 0 < α
  tp : 0 < τ
  lp : 0 < L
  small : 4*α ≤ ρ
  thin : α ≤ 0.001/k
  sparse : (n:ℝ)+1 ≤ α*L
  tiny : 2*k*τ ≤ min δ (1/((j:ℝ)+1))/2

variable {k n j : ℕ} {δ ρ : ℝ}

theorem settings (hk : 0 < k) (n j : ℕ) (hd : 0 < δ) (hp : 0 < ρ) :
    Nonempty (Settings k n j δ ρ) := by
  let α := min (ρ/4) (0.001/k)
  have a : 0 < α := by unfold α; positivity
  obtain ⟨L,hL⟩ := exists_nat_gt (((n:ℝ)+1)/α)
  have p : 0 < (L:ℝ) := lt_trans (by positivity) hL
  refine ⟨⟨α,(min δ (1/((j:ℝ)+1))/2)/(2*k),L,a,by positivity,by exact_mod_cast p,
    ?_,min_le_right _ _,?_,?_⟩⟩
  · linarith only [show α ≤ ρ/4 from min_le_left _ _]
  · rw [mul_comm]
    exact ((div_lt_iff₀ a).mp hL).le
  · rw [mul_div_cancel₀ _ (by positivity)]

def radius (α : ℝ) (N : ℕ) := ⌈α*N⌉₊

theorem Settings.check (S : Settings k n j δ ρ) (hk : 0 < k) :
    ∀ᶠ N : ℕ in atTop,
      let r := radius S.α N
      let b := isolatedFloor k N
      let m := S.α*N + (N*(n+1)/S.L:ℕ)
      0 < b ∧ m + (0.475:ℝ)*N/k ≤ ((b-1:ℕ):ℝ) ∧ m ≤ ρ*N ∧ ((2*r:ℕ):ℝ) ≤ ρ*N := by
  have a := S.ap
  have p := S.lp
  have t := (tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop a
  filter_upwards [t.eventually (eventually_ge_atTop 1)] with N large
  let x := S.α*N
  have y : x ≤ (0.001:ℝ)*N/k := by
    rw [mul_comm (0.001:ℝ),mul_div_assoc]
    exact (mul_comm _ _).trans_le (mul_le_mul_of_nonneg_left S.thin (by positivity))
  have z : ((N*(n+1)/S.L:ℕ):ℝ) ≤ x := by
    have e := Nat.div_mul_le_self (N*(n+1)) S.L
    have g := Nat.cast_le (α:=ℝ) |>.mpr e
    rw [Nat.cast_mul,Nat.cast_mul N (n+1)] at g
    push_cast at g
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (S.L:ℝ))
    unfold x
    linarith only [g,mul_le_mul_of_nonneg_left S.sparse (Nat.cast_nonneg (α:=ℝ) N)]
  have l : 1 ≤ x := large
  have h : (0.475:ℝ)*N/k + 13*x ≤ (0.488:ℝ)*N/k := by
    refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left y (by norm_num))) ?_
    exact le_of_eq (by ring)
  have b : (0.488:ℝ)*N/k < (isolatedFloor k N:ℝ)+1 := Nat.lt_floor_add_one _
  have f : 1 ≤ isolatedFloor k N := by
    have t : 0 ≤ 0.475*(N:ℝ)/k := by positivity
    exact_mod_cast (show 1 ≤ (isolatedFloor k N:ℝ) by linarith only [t,h,b,l])
  have u := mul_le_mul_of_nonneg_right S.small (Nat.cast_nonneg (α:=ℝ) N)
  have q : (radius S.α N:ℝ) < x+1 := Nat.ceil_lt_add_one (by positivity)
  unfold x at z y h l q
  refine ⟨f,?_,?_,?_⟩
  · rw [Nat.cast_sub f,Nat.cast_one]
    linarith only [z,h,b,l]
  · linarith only [z,l,u]
  · push_cast
    linarith only [l,u,q]

end Response.Regular.Twin
