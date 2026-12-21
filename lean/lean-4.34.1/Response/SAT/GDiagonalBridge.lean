module

public import Response.SAT.GDiagonalBound
public import Response.SAT.GRange
@[expose] public section

noncomputable section
namespace Response.SAT.Frame.Diag

set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

theorem rim_low : ∀ i : Fin 275, boundary i ≤ double (min i.val 73) := by
  decide +kernel

theorem declining : ∀ i : Fin 73, double (i.val+1) ≤ double i := by
  decide +kernel

theorem antitone {i j : ℕ} (h : i ≤ j) (hj : j ≤ 73) : double j ≤ double i := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    exact le_trans (declining ⟨j,by omega⟩) (ih (by omega))

def Checked : Prop := ∀ k : ℕ, k < 275 → passed k = true

theorem endpoints (p : Checked) {j : ℕ} (hj : j < 275) : ends j = true := by
  exact (Bool.and_eq_true_iff.mp (p j hj)).2

theorem physical (p : Checked) {j : ℕ} (hj : j < 275) :
    priceZ mini false 1 (gnode j) ≤ (single j:ℝ)/10^10 := by
  rw [node_eq]
  exact price_base (endpoints p hj)

theorem boundary_bound (p : Checked) {i j : ℕ} (hj : j ≤ 73) (hi : i ≤ 201) :
    priceZ mini true 1 (gnode (i+j)) ≤ (double j:ℝ)/10^10 := by
  have he := endpoints p (show i+j < 275 by omega)
  have hu := price_up 0 (i+j) 0
  simp only [add_zero,mul_zero, Grid,pow_zero] at hu
  rw [node_eq]
  refine hu.trans ?_
  have hb : bill 0 (i+j) 0 ≤ boundary (i+j) := (of_decide_eq_true he).2
  have h₁ : boundary (i+j) ≤ double (min (i+j) 73) :=
    rim_low ⟨i+j, by omega⟩
  have h₂ := hb.trans (h₁.trans (antitone (show j ≤ min (i+j) 73 by omega) (min_le_right _ _)))
  exact div_le_div_of_nonneg_right (by exact_mod_cast h₂) (by positivity)

theorem core {i j h : ℕ} (p : Checked) (g : check i j h = true)
    (hi : i+h ≤ 201) (hj : j+h ≤ 73) :
    priceZ mini true (gnode (i+h)) (gnode (j+h)) +
      priceZ mini false 1 (gnode (i+h+(j+h))) ≤ (summed (j+h):ℝ)/10^10 ∧
    priceZ mini true (gnode (i+h)) (gnode (j+h)) ≤ (double (j+h):ℝ)/10^10 := by
  have he := physical p (show i+h+(j+h) < 275 by omega)
  have hm : priceZ mini true (gnode (i+h)) (gnode (j+h)) ≤ (bill i j h:ℝ)/10^10 := by
    rw [node_eq,node_eq]
    exact price_up _ _ _
  obtain ⟨hs,hb⟩ : bill i j h + single (i+j+2*h) ≤ summed (j+h) ∧
      bill i j h ≤ double (j+h) := of_decide_eq_true g
  refine ⟨(add_le_add hm he).trans ?_,hm.trans ?_⟩
  · rw [←add_div,show i+h+(j+h)=i+j+2*h by omega]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hs) (by positivity)
  · exact div_le_div_of_nonneg_right (by exact_mod_cast hb) (by positivity)

theorem rectangle (p : Checked) {i j : ℕ} (hi : i ≤ 201) (hj : j ≤ 73) :
    priceZ mini true (gnode i) (gnode j) +
      priceZ mini false 1 (gnode (i+j)) ≤ (summed j:ℝ)/10^10 ∧
    priceZ mini true (gnode i) (gnode j) ≤ (double j:ℝ)/10^10 := by
  rcases le_total j i with h|h
  · have hl := (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp (p (i-j) (by omega))).1).1
    have he : check (i-j) 0 j = true :=
      List.all_eq_true.mp hl j (List.mem_range.mpr (by omega))
    simpa only [Nat.sub_add_cancel h, zero_add] using core p he (by omega) (by omega)
  · have hl := (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp (p (j-i) (by omega))).1).2
    have he : check 0 (j-i) i = true :=
      List.all_eq_true.mp hl i (List.mem_range.mpr (by omega))
    simpa only [Nat.sub_add_cancel h, zero_add] using core p he (by omega) (by omega)

theorem to_table (p : Checked) : GridTable := by
  have he : (Horner.unit:ℝ) = 10^10 := by norm_num [Horner.unit]
  constructor
  · intro j hj
    rw [he]
    exact physical p (show j < 275 by omega)
  · intro j hj i hi
    rw [he]
    exact (rectangle p hi hj).1
  · intro j hj i hi
    rw [he]
    exact (rectangle p hi hj).2
  · intro j hj i hi
    rw [he]
    exact boundary_bound p hj hi

end Response.SAT.Frame.Diag
