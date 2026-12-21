module

public import TrueFourCycleNativeInitialSectorNormalization
@[expose] public section

/-! Sort only paid gates. Unpaid coordinates need not be revealed
or assigned to either hybrid. Restoring up to three deleted slots
to the advertised common factorial costs a fixed inverse-window
power and only a cubic polynomial in total word length. -/
namespace JSP960.TrueFourCycle
noncomputable section

theorem remove_unpaid_mark_slots_factorial_cost
    (m k e : ℕ) (hKm : k≤m) (hE : m-k≤e)
    {α : ℝ} (hA : 0<α) (hA₁ : α≤1) :
    α^k/(k.factorial:ℝ)≤(((m+1:ℕ):ℝ)/α)^e*(α^m/(m.factorial:ℝ)) := by
  set d := m-k with hd
  have hm : m=k+d := by omega
  have hD : d≤e := hE
  have hBn : (1:ℝ)≤((m+1:ℕ):ℝ)/α := by
    apply (le_div_iff₀ hA).mpr
    norm_num
    linarith [Nat.cast_nonneg (α:=ℝ) m]
  have hFact : (m.factorial:ℝ)≤(k.factorial:ℝ)*(((m+1:ℕ):ℝ)^d) := by
    have hNat : (k+d).factorial≤k.factorial*(k+d+1)^d := by
      induction d with
      | zero => simp
      | succ j ih =>
        have hM : (k+j+1)^j≤(k+(j+1)+1)^j :=
          Nat.pow_le_pow_left (by omega) _
        have h1 := ih.trans (Nat.mul_le_mul_left _ hM)
        rw [show k+(j+1)=k+j+1 by omega,Nat.factorial_succ]
        rw [pow_succ]
        simpa only [Nat.add_assoc, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using
          Nat.mul_le_mul h1 (show k+j+1≤k+(j+1)+1 by omega)
    exact_mod_cast (show m.factorial≤k.factorial*(m+1)^d by simpa only [hm] using hNat)
  have hZero : (0:ℝ)<(m.factorial:ℝ) := by positivity
  have hK : (0:ℝ)<(k.factorial:ℝ) := by positivity
  have h1 : α^k/(k.factorial:ℝ)≤(((m+1:ℕ):ℝ)/α)^d*(α^m/(m.factorial:ℝ)) := by
    rw [div_pow]
    rw [show α^m=α^k*α^d by rw [←pow_add,←hm]]
    have hAp : α^d≠0 := pow_ne_zero _ hA.ne'
    rw [show ((↑(m+1):ℝ)^d/α^d)*(α^k*α^d/(m.factorial:ℝ))=
        (α^k*((↑(m+1):ℝ)^d))/(m.factorial:ℝ) by field_simp [hAp]; ring]
    apply (div_le_div_iff₀ hK hZero).mpr
    have h := mul_le_mul_of_nonneg_left hFact (by positivity : 0≤α^k)
    convert h using 1; ring
  exact h1.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hBn hD) (by positivity))

end
end JSP960.TrueFourCycle

