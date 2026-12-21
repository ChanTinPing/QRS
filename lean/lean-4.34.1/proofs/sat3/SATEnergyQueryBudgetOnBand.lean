module

public import SATEnergyActualBothStocks
public import SATEnergyMacroRootOldOwners
public import SATEnergyBoundedRootRate
@[expose] public section

/-! A uniform denominator budget for every live query of one true macro root. -/
noncomputable section
open scoped Classical BigOperators
open Finset Response.ER Response.SATGraph Response.SATGraph.Bipartite Response.SATGraph.Slate
namespace Response.SATModel.EnergyBridge

set_option exponentiation.threshold 450 in
theorem fixed_root_gap (t N : ℕ) (ht : 2+2*N≤t) :
    t^300+2*N<t^390 := by
  have htpos : 0<t := by omega
  have ht2 : 2≤t := by omega
  have h₁ : t≤t^300 := by
    simpa only [pow_one] using Nat.pow_le_pow_right htpos (show (1:ℕ)≤300 by decide)
  have h₂ : t^300+t^300≤t^390 := by
    rw [← Nat.mul_two]
    exact (Nat.mul_le_mul_left _ ht2).trans (by
      rw [← pow_succ]
      exact Nat.pow_le_pow_right htpos (by decide))
  omega

theorem queryBudget_from_band {S C : Type} [Fintype S] {rev : C → C} {col : S → C}
    (P : Pairing rev col) (next : List (S×S) → S) (n N H Cmin D o : ℕ)
    (hn : n≤N) (hc : H+2*N<Cmin) (ho : o≤1+2*N)
    (hs : P.stock (col (next (mateTrace P next n)))≤H)
    (hF : Cmin≤Nat.card (AllColour col (col (next (mateTrace P next n)))))
    (hG : Cmin≤Nat.card (FullOpposite rev col (next (mateTrace P next n)))) :
    let x := next (mateTrace P next n)
    let a := col x
    let old := tracePins P next n
    P.stock a<Nat.card (UnseenColour col old a) ∧
    ((P.stock a:ℝ)/Nat.card (UnseenColour col old a) +
      ((blockedOpposite rev col x old).card:ℝ)/Nat.card (FullOpposite rev col x) +
      ((o*D:ℕ):ℝ)/Nat.card (FullOpposite rev col x)) ≤
    (H:ℝ)/((Cmin:ℝ)-2*N) + ((2*N+(1+2*N)*D:ℕ):ℝ)/Cmin := by
  dsimp only
  let x := next (mateTrace P next n)
  let a := col x
  let old := tracePins P next n
  have hp : old.card≤2*n := tracePins_card P next n
  have hlow : Cmin≤Nat.card (UnseenColour col old a)+2*N := by
    have h := class_less_pins (col:=col) old a
    simp only [← Nat.card_eq_fintype_card] at h
    have hc' : Cmin≤Nat.card (AllColour col a) := hF
    omega
  have hs' : P.stock a≤H := hs
  constructor
  · change P.stock a<Nat.card (UnseenColour col old a)
    omega
  have hC : 0<(Cmin:ℝ) := by exact_mod_cast (show 0<Cmin by omega)
  have hD : 0<(Cmin:ℝ)-2*N := by
    exact sub_pos.mpr (by exact_mod_cast (show 2*N<Cmin by omega))
  have hlo : (Cmin:ℝ)-2*N≤Nat.card (UnseenColour col old a) := by
    apply sub_le_iff_le_add.mpr
    exact_mod_cast hlow
  have hU : 0<(Nat.card (UnseenColour col old a):ℝ) := hD.trans_le hlo
  have hfull : (Cmin:ℝ) ≤ Nat.card (FullOpposite rev col x) := by exact_mod_cast hG
  have hp' : (blockedOpposite rev col x old).card≤2*N := by
    exact (blockedOpposite_le (rev:=rev) (col:=col) old x).trans (hp.trans (Nat.mul_le_mul_left 2 hn))
  have hm : (o*D:ℕ)≤(1+2*N)*D := Nat.mul_le_mul_right _ ho
  change ((P.stock a:ℝ)/Nat.card (UnseenColour col old a) +
    ((blockedOpposite rev col x old).card:ℝ)/Nat.card (FullOpposite rev col x) +
    ((o*D:ℕ):ℝ)/Nat.card (FullOpposite rev col x))≤_
  rw [add_assoc,← add_div]
  refine add_le_add ?_ ?_
  · exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr hs') hU.le).trans
      (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hD hlo)
  · have htop : ((blockedOpposite rev col x old).card:ℝ)+((o*D:ℕ):ℝ)≤((2*N+(1+2*N)*D:ℕ):ℝ) := by
      exact_mod_cast Nat.add_le_add hp' hm
    exact (div_le_div_of_nonneg_right htop (hC.trans_le hfull).le).trans
      (div_le_div_of_nonneg_left (by positivity) hC hfull)

#print axioms queryBudget_from_band
end Response.SATModel.EnergyBridge
