module


public import BookPrivateCavitySameMStaticObservedCyclePositive
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open Reservoir
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def tinyCodegreeCap (n : ℝ) (L : ℕ) : ℕ := ⌊n^((1:ℝ)/(16*(3*(L:ℝ)+1)))⌋₊

theorem near_geometry_power_budget (n : ℝ) (L : ℕ) (hn : 1≤n) :
    ((tinyCodegreeCap n L:ℝ)+1)*((2*L+2)*((L+1)*(max (tinyCodegreeCap n L) 1)^L)^3:ℕ)
       ≤ (2*((2*L+2):ℝ)*((L:ℝ)+1)^3)*n^(1/16:ℝ) := by
  let α : ℝ := 1/(16*(3*(L:ℝ)+1))
  let x := n^α
  let D := tinyCodegreeCap n L
  have hx : 1≤x := Real.one_le_rpow hn (by positivity)
  have hD : (D:ℝ)≤x := Nat.floor_le (by positivity)
  have hM : (max D 1:ℕ)≤x := by simpa only [Nat.cast_max,Nat.cast_one] using max_le hD hx
  push_cast
  rw [←show n^(α*(3*(L:ℝ)+1))=n^(1/16:ℝ) by
    congr 1
    dsimp [α]; field_simp; ring]
  calc
    _ ≤ (2*x)*((2*(L:ℝ)+2)*(((L:ℝ)+1)*x^L)^3) := by
      change ((D:ℝ)+1)*((2*(L:ℝ)+2)*(((L:ℝ)+1)*(max (D:ℝ) 1)^L)^3)≤_
      have hM' : max (D:ℝ) 1 ≤ x := max_le hD hx
      gcongr; linarith
    _ = _ := by
      calc
        _ = (2*(2*(L:ℝ)+2)*((L:ℝ)+1)^3)*(x^(3*L+1)) := by
          rw [mul_pow,←pow_mul,pow_add,pow_one,Nat.mul_comm 3 L]
          ring
        _ = _ := by
          congr 1
          rw [show x^(3*L+1)=x^((3*L+1:ℕ):ℝ) by rw [Real.rpow_natCast]]
          dsimp [x]
          rw [←Real.rpow_mul (by positivity)]
          push_cast
          ring_nf

theorem normalized_near_error_powers {k : ℕ} (P : StaticParityGraphType V k→ℝ)
    (hP : ∀ G,0≤P G) (kept : StaticParityGraphType V k→Bool)
    (L : ℕ) (hL : 3≤L) (n C : ℝ) (hn : 1≤n) (hC : 0≤C)
    (hCenter : ∀ G,kept G=true→|physicalColorCenter G.1|≤1)
    (hD : ∀ G,kept G=true→∀ x y,x≠y →
      (Finset.univ.filter (fun z=>G.1 x z=true ∧ G.1 y z=true)).card≤tinyCodegreeCap n L)
    (hCycle : staticCommonGatedMoment P kept (fullXorCycleTotal (Finset.Icc 3 (2*L+2)))≤
      C*n^(2+1/16:ℝ)) :
    staticCommonGatedMoment P kept (fun G=>physicalNearDuplicates G.1 (physicalColorCenter G.1) L)/
      (n^2*Real.sqrt n) ≤ (2*(2*(L:ℝ)+2)*((L:ℝ)+1)^3)*C*n^(-3/8:ℝ) ∧
    staticCommonGatedMoment P kept (fun G=>physicalStaleChordCount G.1 L)/
      (n^2*Real.sqrt n) ≤ (2*(2*(L:ℝ)+2)*((L:ℝ)+1)^3)*C*n^(-3/8:ℝ) := by
  let D := tinyCodegreeCap n L
  let a : ℝ := 2*(2*(L:ℝ)+2)*((L:ℝ)+1)^3
  have hr := near_geometry_power_budget n L hn
  have hn₀ : 0<n := by linarith
  have hr' : (((2*L+2)*((L+1)*(max D 1)^L)^2:ℕ):ℝ)≤a*n^(1/16:ℝ) := by
    refine le_trans (b:=((D:ℝ)+1)*(((2*L+2)*((L+1)*(max D 1)^L)^3:ℕ):ℝ)) ?_ hr
    have h3 : ((L+1)*(max D 1)^L)^2≤((L+1)*(max D 1)^L)^3 :=
      pow_le_pow_right₀ (Nat.mul_pos (by omega) (pow_pos (by omega) _)) (by decide : 2≤3)
    refine (show (((2*L+2)*((L+1)*(max D 1)^L)^2:ℕ):ℝ) ≤
      (((2*L+2)*((L+1)*(max D 1)^L)^3:ℕ):ℝ) by exact_mod_cast Nat.mul_le_mul_left _ h3).trans ?_
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith [show (0:ℝ)≤D from Nat.cast_nonneg D])
  have halg : a*n^(1/16:ℝ)*(C*n^(2+1/16:ℝ))/(n^2*Real.sqrt n)=a*C*n^(-3/8:ℝ) := by
    rw [show a*n^(1/16:ℝ)*(C*n^(2+1/16:ℝ))= (a*C)*(n^(1/16:ℝ)*n^(2+1/16:ℝ)) by ring,
      ←Real.rpow_add hn₀,Real.sqrt_eq_rpow, show n^2=n^(2:ℝ) by norm_num,
      ←Real.rpow_add hn₀,mul_div_assoc,←Real.rpow_sub hn₀]
    norm_num
  have h1 := actualCommon_near_duplicates_budget P hP kept (fun G=>physicalColorCenter G.1)
    L D 1 (C*n^(2+1/16:ℝ)) (by norm_num) hCenter hD hCycle
  have h2 := actualCommon_internal_chord_budget P hP kept L D hL (C*n^(2+1/16:ℝ)) hD hCycle
  exact ⟨(div_le_div_of_nonneg_right (h1.trans (mul_le_mul_of_nonneg_right hr (by positivity))) (by positivity)).trans_eq halg,
    (div_le_div_of_nonneg_right (h2.trans (mul_le_mul_of_nonneg_right hr' (by positivity))) (by positivity)).trans_eq halg⟩

end JSP960.BookPrivateCavity.SameM

