module

-- UNVERIFIED recovery draft: awaiting sole-compiler replay.
public import TrueFourCycleAdjacentDiagonalEffectiveLoss
@[expose] public section

/-! A nonnegative heterogeneous link word, constrained to a final
common-neighbor target. The first visit to a fixed trap or the final
legal landing pays a restricted row, without any independence of
the graph target and the start. -/
namespace JSP960.TrueFourCycle
open scoped BigOperators
noncomputable section
local instance (P : Prop) : Decidable P := Classical.propDecidable P

def endpointWordPay {V : Type*} [Fintype V] (target : V→Prop) :
    List (V→V→ℝ)→V→ℝ
  | [], x => if target x then 1 else 0
  | M::Ms, x => ∑ y,M x y * endpointWordPay target Ms y

theorem endpoint_word_pay_le {V : Type*} [Fintype V]
    (target : V→Prop) (Ms : List (V→V→ℝ)) {s : ℝ} (hs : 0≤s)
    (h0 : ∀ M∈Ms,∀ x y,0≤M x y) (hRow : ∀ M∈Ms,∀ x,(∑ y,M x y)≤s)
    (x : V) :
    endpointWordPay target Ms x≤s^Ms.length := by
  classical
  induction Ms generalizing x with
  | nil =>
    by_cases h : target x <;> simp [endpointWordPay,h]
  | cons M Ms ih =>
    have hT (A : V→V→ℝ) (hA : A∈Ms) := h0 A (List.mem_cons_of_mem _ hA)
    have hR (A : V→V→ℝ) (hA : A∈Ms) := hRow A (List.mem_cons_of_mem _ hA)
    calc
      _ ≤ ∑ y,M x y*s^Ms.length :=
        Finset.sum_le_sum (fun y _=>
          mul_le_mul_of_nonneg_left (ih hT hR y) (h0 M (by simp) x y))
      _ ≤ s^Ms.length*s := by
        rw [←Finset.sum_mul]
        exact (mul_le_mul_of_nonneg_right (hRow M (by simp) x) (pow_nonneg hs _)).trans_eq (mul_comm _ _)
      _ = _ := by simp [pow_succ]

theorem endpoint_word_restricted_pay {V : Type*} [Fintype V]
    (target trap : V→Prop) (M : V→V→ℝ) (Ms : List (V→V→ℝ))
    {s τ b : ℝ} (hs : 1≤s) (hτ : 0≤τ) (hb : 0≤b)
    (h0 : ∀ A∈M::Ms,∀ x y,0≤A x y)
    (hRow : ∀ A∈M::Ms,∀ x,(∑ y,A x y)≤s)
    (hTrap : ∀ A∈M::Ms,∀ x,(∑ y,if trap y then A x y else 0)≤τ)
    (hFinal : ∀ A∈M::Ms,∀ x,¬trap x→(∑ y,if target y then A x y else 0)≤b)
    (x : V) (hx : ¬trap x) :
    endpointWordPay target (M::Ms) x≤(b+(Ms.length:ℝ)*τ)*s^Ms.length := by
  classical
  induction Ms generalizing x M with
  | nil =>
    have hh := hFinal M (by simp) x hx
    change (∑ y,M x y*(if target y then 1 else 0))≤_
    simpa only [mul_ite,mul_one,mul_zero,List.length_nil,Nat.cast_zero,
      zero_mul,add_zero,pow_zero,mul_one] using hh
  | cons A Ms ih =>
    let W := A::Ms
    have hw (B : V→V→ℝ) (hB : B∈W) : B∈M::W := List.mem_cons_of_mem _ hB
    have hRest (y : V) :
        endpointWordPay target W y≤s^W.length :=
      endpoint_word_pay_le target W (by linarith) (fun B hB=>h0 B (hw B hB))
        (fun B hB=>hRow B (hw B hB)) y
    let L := (b+(Ms.length:ℝ)*τ)*s^Ms.length
    have hGood (y : V) (hy : ¬trap y) : endpointWordPay target W y≤L :=
      ih A (fun B hB=>h0 B (hw B hB)) (fun B hB=>hRow B (hw B hB))
        (fun B hB=>hTrap B (hw B hB)) (fun B hB=>hFinal B (hw B hB)) y hy
    have hL : 0≤L := by unfold L; positivity
    have hBound (y : V) :
        M x y*endpointWordPay target W y≤M x y*L+(if trap y then M x y else 0)*s^W.length := by
      have hm := h0 M (by simp) x y
      by_cases hy : trap y
      · rw [ite_eq_left hy]
        exact (mul_le_mul_of_nonneg_left (hRest y) hm).trans
          (le_add_of_nonneg_left (mul_nonneg hm hL))
      · rw [ite_eq_right hy,zero_mul,add_zero]
        exact mul_le_mul_of_nonneg_left (hGood y hy) hm
    change (∑ y,M x y*endpointWordPay target W y)≤_
    calc
      _ ≤ ∑ y,(M x y*L+(if trap y then M x y else 0)*s^W.length) :=
        Finset.sum_le_sum (fun y _=>hBound y)
      _ = (∑ y,M x y)*L+(∑ y,if trap y then M x y else 0)*s^W.length := by
        rw [Finset.sum_add_distrib,Finset.sum_mul,Finset.sum_mul]
      _ ≤ s*L+τ*s^W.length :=
        add_le_add (mul_le_mul_of_nonneg_right (hRow M (by simp) x) hL)
          (mul_le_mul_of_nonneg_right (hTrap M (by simp) x) (by positivity))
      _ = _ := by
        dsimp [W,L]
        rw [pow_succ]
        push_cast
        ring

end
end JSP960.TrueFourCycle
