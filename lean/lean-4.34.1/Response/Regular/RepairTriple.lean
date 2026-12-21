module

public import Response.Regular.RepairMassMean
public import Response.Regular.RepairSupply
@[expose] public section

open Finset Response.Regular.SelfClass
open scoped Classical
noncomputable section
namespace Response.Regular.Repair

variable {W V Ω : Type} [DecidableEq W] [Fintype V] {U : Finset W} {t : Finset Ω}
    {r : Ω → W → W} (D : SelfClass U t r) (src : W → V) (R : W → W → Prop)

theorem triple {x y z : Ω → ℝ} {a b c : ℝ} (p : 0 < a) (q : 0 < b) (u : 0 < c)
    (nn : ∀ ω ∈ t, 0 ≤ x ω ∧ 0 ≤ y ω ∧ 0 ≤ z ω)
    (hx : (∑ ω ∈ t, x ω) ≤ a/8*t.card)
    (hy : (∑ ω ∈ t, y ω) ≤ b/8*t.card)
    (hz : (∑ ω ∈ t, z ω) ≤ c/8*t.card)
    {s : Finset Ω} (h : ∀ ω ∈ t, x ω ≤ a → y ω ≤ b → z ω ≤ c → ω ∈ s) :
    (t.card:ℝ) ≤ 2*s.card := by
  have e (ω) (hw : ω ∈ t) :
      1 ≤ (if ω ∈ s then (1:ℝ) else 0)+x ω/a+y ω/b+z ω/c := by
    obtain ⟨px,py,pz⟩ := nn ω hw
    have d := div_nonneg px p.le
    have f := div_nonneg py q.le
    have g := div_nonneg pz u.le
    split
    · linarith
    next n =>
      by_cases l : x ω ≤ a
      · by_cases m : y ω ≤ b
        · have k := (one_lt_div u).mpr (lt_of_not_ge (fun z => n (h ω hw l m z)))
          linarith
        · linarith [(one_lt_div q).mpr (lt_of_not_ge m)]
      · linarith [(one_lt_div p).mpr (lt_of_not_ge l)]
  have sum := sum_le_sum e
  rw [sum_const,nsmul_eq_mul,mul_one,sum_add_distrib,sum_add_distrib,sum_add_distrib,
    ← sum_filter,sum_const,nsmul_eq_mul,mul_one,← sum_div,← sum_div,← sum_div] at sum
  have sub := Nat.cast_le (α:=ℝ) |>.mpr
    (card_le_card (show t.filter (· ∈ s) ⊆ s from fun _ hv => (mem_filter.mp hv).2))
  have x0 := (div_le_iff₀ p).mpr (show (∑ ω ∈ t, x ω) ≤ (t.card:ℝ)/8*a by linarith only [hx])
  have y0 := (div_le_iff₀ q).mpr (show (∑ ω ∈ t, y ω) ≤ (t.card:ℝ)/8*b by linarith only [hy])
  have z0 := (div_le_iff₀ u).mpr (show (∑ ω ∈ t, z ω) ≤ (t.card:ℝ)/8*c by linarith only [hz])
  linarith only [sum,sub,x0,y0,z0,Nat.cast_nonneg (α:=ℝ) t.card]

end Response.Regular.Repair
