module

public import Response.SAT.GHorner
public import Response.SAT.GDiagonalTable
@[expose] public section

namespace Response.SAT.Frame.Margin

def errorUnits : ℕ := 54284172

def spend (j : ℕ) : ℕ :=
  10000000000*(Diag.single j + errorUnits) + (44774*100000)*Diag.summed j +
    44774^2*Diag.double j

def verify (j k : ℕ) : Prop :=
  spend k + 19540000000*Horner.loss j ≤ 19540000000*Horner.charge k

instance (j k : ℕ) : Decidable (verify j k) := by unfold verify; infer_instance

def passed (j : ℕ) : Prop := verify j j ∧ verify j (j+1)

instance (j : ℕ) : Decidable (passed j) := by unfold passed; infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
theorem all_checked : ∀ j : Fin 73, passed j := by
  decide +kernel

theorem error_sound :
    17*(0.0000302 + 0.142*(169/320000)/4) +
      0.44774*(93+17)*(0.0000302+2*0.142*(169/320000)/4) +
      93*0.44774^2*(0.0000302+2*0.142*(169/320000)/4) ≤
      (errorUnits : ℝ)/Horner.unit := by
  norm_num [errorUnits,Horner.unit]

theorem endpoint {j k : ℕ} (h : verify j k) :
    (Diag.single k : ℝ)/Horner.unit + (errorUnits : ℝ)/Horner.unit +
      0.44774*((Diag.summed k : ℝ)/Horner.unit) +
      0.44774^2*((Diag.double k : ℝ)/Horner.unit) +
      1.954*((Horner.loss j : ℝ)/Horner.unit) ≤
      1.954*((Horner.charge k : ℝ)/Horner.unit) := by
  unfold verify spend at h
  have hr : ((10000000000:ℕ)*(Diag.single k + errorUnits) + (44774*100000)*Diag.summed k +
      44774^2*Diag.double k+19540000000*Horner.loss j : ℕ) ≤
      (19540000000:ℕ)*Horner.charge k := h
  have he := Nat.cast_le (α:=ℝ) |>.mpr hr
  push_cast at he
  unfold Horner.unit
  linarith only [he]

theorem cells (j : Fin 73) : verify j j ∧ verify j (j+1) := all_checked j

noncomputable def leftTotal (k : ℕ) : ℝ :=
  (Diag.single k : ℝ)/Horner.unit + 0.44774*((Diag.summed k : ℝ)/Horner.unit) +
    0.44774^2*((Diag.double k : ℝ)/Horner.unit)

theorem continuous (j : Fin 73) {s t D : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s+t=1)
    (hD : D=s*Horner.rootNode (j+1)^2+t*Horner.rootNode j^2) :
    let x₀ := Horner.rootNode (j+1)
    let x₁ := Horner.rootNode j
    let y := s*x₀+t*x₁
    let a := s*x₀/y
    let b := t*x₁/y
    a*leftTotal (j+1)+b*leftTotal j+(errorUnits : ℝ)/Horner.unit ≤
      1.954*(Real.sqrt D * poly exactCap 400 (1-D)) := by
  dsimp only
  let x₀ := Horner.rootNode (j+1)
  let x₁ := Horner.rootNode j
  let y := s*x₀+t*x₁
  let a := s*x₀/y
  let b := t*x₁/y
  let e := (errorUnits : ℝ)/Horner.unit
  let ℓ := (Horner.loss j : ℝ)/Horner.unit
  let q := fun k => (Horner.charge k : ℝ)/Horner.unit
  change a*leftTotal (j+1)+b*leftTotal j+e ≤ _
  have hx₀ : 0 < x₀ := Horner.root_pos _
  have hx₁ : 0 < x₁ := Horner.root_pos _
  have hy : 0 < y := by
    rcases lt_or_ge 0 s with hps | hn
    · exact add_pos_of_pos_of_nonneg (mul_pos hps hx₀) (mul_nonneg ht hx₁.le)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hs hx₀.le)
        (mul_pos (show 0 < t by linarith) hx₁)
  have ha : 0 ≤ a := div_nonneg (mul_nonneg hs hx₀.le) hy.le
  have hb : 0 ≤ b := div_nonneg (mul_nonneg ht hx₁.le) hy.le
  have hab : a+b=1 := by
    unfold a b
    rw [← add_div, ← show y=s*x₀+t*x₁ from rfl, div_self hy.ne']
  have h₀ : leftTotal (j+1)+e+1.954*ℓ ≤ 1.954*q (j+1) := by
    have he := endpoint (all_checked j).2
    change (Diag.single ((j:ℕ)+1) : ℝ)/Horner.unit + e +
      0.44774*((Diag.summed ((j:ℕ)+1) : ℝ)/Horner.unit) +
      0.44774^2*((Diag.double ((j:ℕ)+1) : ℝ)/Horner.unit) + 1.954*ℓ ≤
      1.954*q (j+1) at he
    unfold leftTotal
    linarith only [he]
  have h₁ : leftTotal j+e+1.954*ℓ ≤ 1.954*q j := by
    have he := endpoint (all_checked j).1
    change (Diag.single (j:ℕ) : ℝ)/Horner.unit + e +
      0.44774*((Diag.summed (j:ℕ) : ℝ)/Horner.unit) +
      0.44774^2*((Diag.double (j:ℕ) : ℝ)/Horner.unit) + 1.954*ℓ ≤ 1.954*q j at he
    unfold leftTotal
    linarith only [he]
  have hgrid := Horner.grid_h j hs ht hst hD
  change (s*x₀*q (j+1)+t*x₁*q j)/y-ℓ ≤ _ at hgrid
  have hq : (s*x₀*q (j+1)+t*x₁*q j)/y = a*q (j+1)+b*q j := by
    unfold a b
    rw [add_div, div_mul_eq_mul_div, div_mul_eq_mul_div]
  rw [hq] at hgrid
  have e₀ := mul_le_mul_of_nonneg_left h₀ ha
  have e₁ := mul_le_mul_of_nonneg_left h₁ hb
  have en := mul_le_mul_of_nonneg_left hgrid (by norm_num : 0 ≤ (1.954:ℝ))
  nlinarith only [en,e₀,e₁,show (a+b)*(e+1.954*ℓ)=e+1.954*ℓ by rw [hab,one_mul]]

end Response.SAT.Frame.Margin
#print axioms Response.SAT.Frame.Margin.all_checked
#print axioms Response.SAT.Frame.Margin.endpoint
#print axioms Response.SAT.Frame.Margin.continuous
