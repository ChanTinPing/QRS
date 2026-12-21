module

public import Response.Regular.RowCosts
@[expose] public section

open Real
noncomputable section
namespace Response.Regular
variable {C : Type*} [Fintype C] [DecidableEq C] {d : ℕ} {p : ℝ}

def totalPrice (ν : TwoWords C d → ℝ) (p : ℝ) (H J : Labels C → Labels C → ℝ) :=
  (∑ a, cost (fiber centres ν a) (fiber (centres (d:=d)) (pairedLaw p) a)) +
    ((d+1:ℕ):ℝ)*gapEnergy H J

def squarePrice (p : ℝ) (H : Labels C → Labels C → ℝ) :=
  (Fintype.card C:ℝ) * ∑ a, (out H a-pairPort p a)^2

def WordCosts (C : Type*) [Fintype C] [DecidableEq C] (d : ℕ) (p : ℝ) : Prop :=
  ∀ (ν : TwoWords C d → ℝ) (H : Labels C → Labels C → ℝ),
    PortLaw ν wordPorts H → (∀ x, 0 ≤ ν x) → Coupling p ν →
    let k := Fintype.card C
    let J := tensor (C:=C) (q p k) p
    let r := fiber centres ν
    let μ := fiber (centres (d:=d)) (pairedLaw p)
    let E := rowError H J
    let V := basicSize (squarePrice p H) E
    (∑ x, cost (ν x) (pairedLaw p x)) ≤
      ((d+1:ℕ):ℝ)/2 * ∑ a, ∑ b, cost (H a b) (productTable J (pairPort p) a b) →
    (∀ a, 0 ≤ r a) ∧ (∀ a, 0 < μ a) ∧
    (∑ a, r a*softRow a) ≤ 8/(k:ℝ) ∧ (∑ a, r a*E a) ≤ 2*gapEnergy H J ∧
    RowCosts k (totalPrice ν p H J) r μ E V (maskSize (reciprocalRoot k) V)

theorem square_price_bound {k n S E D₀ D₁ : ℝ} (hk : 0 < k) (hl : 4 ≤ log k)
    (hd : k ≤ n) (hn : 1 ≤ n) (he : 0 ≤ E) (hc : 0 ≤ D₀) (h : 0 ≤ D₁)
    (edge : D₁ ≤ 544*D₀ + 15000000*E) (sq : S ≤ 4*cellScale k 1*D₁) :
    k*S ≤ 60000000*(D₀+n*E) ∧ 2*E ≤ 2*(D₀+n*E)/k ∧
      6*E+6*D₀ ≤ 6*(D₀+n*E) := by
  have p : 0 < log k := by linarith
  have a : k*(4*cellScale k 1) ≤ 4 := by
    unfold cellScale
    field_simp
    linarith
  have b := mul_le_mul_of_nonneg_left sq hk.le
  rw [← mul_assoc] at b
  refine ⟨?_,(le_div_iff₀ hk).mpr ?_,?_⟩
  · linarith only [b,mul_le_mul_of_nonneg_right a h,edge,hc,mul_le_mul_of_nonneg_right hn he]
  · linarith only [hc,mul_le_mul_of_nonneg_right hd he]
  · linarith only [mul_le_mul_of_nonneg_right hn he]

end Response.Regular
