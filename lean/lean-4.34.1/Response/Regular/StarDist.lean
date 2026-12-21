module

public import Response.Regular.TypePayment
public import Response.Regular.TapeMass
@[expose] public section

open Finset Real Filter Topology Response.ER Response.ER.Profile
open scoped Classical
noncomputable section
namespace Response.Regular
variable {C : Type} [Fintype C] [DecidableEq C] {d : ℕ} {p : ℝ}

abbrev StarWord (C : Type) (d : ℕ) := Fin d → Option C

def starDist (hl : ∀ c, 0 < plantedLetter C p c) (hz : 0 < Z p (Fintype.card C) d) :
    Probe.Law (StarWord C d) where
  w := starLaw p
  nonneg x := by
    refine div_nonneg ?_ hz.le
    split
    · exact prod_nonneg fun i _ => (hl _).le
    · exact le_rfl
  total := star_total hz

def wordLabel (x : StarWord C (d+1)) (i : Fin (d+1)) := (portPair x i).swap

theorem induced_head (hl : ∀ c, 0 < plantedLetter C p c)
    (hz : 0 < Z p (Fintype.card C) (d+1)) (a : Option C × Option C) :
    (inducedLaw wordLabel (starDist hl hz)).w a = headTable p d a.2 a.1 := by
  have t (x : StarWord C (d+1)) :
      starLaw p x * (letterCounts wordLabel x a:ℝ) =
      ∑ i, if portPair x i = (a.2,a.1) then starLaw p x else 0 := by
    rw [letterCounts,hist_sum,Nat.cast_sum,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have e : wordLabel x i = a ↔ portPair x i = (a.2,a.1) := by
      exact ⟨fun h => (Prod.swap_swap _).symm.trans (congrArg Prod.swap h),
        fun h => congrArg Prod.swap h⟩
    simp [e]
  simp only [inducedLaw,starDist,t]
  rw [sum_comm]
  simp only [selected_site,sum_const,nsmul_eq_mul,card_univ]
  rw [mul_div_cancel_left₀ _ (by positivity)]

def blankWord (C : Type) (d : ℕ) : StarWord C d := fun _ => none

theorem blank_absent : absent (hardSet C) (blankWord C d) = hardSet C := by
  ext a
  cases a <;> simp [absent,hardSet,blankWord]

theorem blank_label (k : 2 ≤ Fintype.card C) (i : Fin (d+1)) :
    wordLabel (blankWord C (d+1)) i = (none,none) := by
  have t : signal (blankWord C d) = none := by
    unfold signal
    simp [blank_absent,hard_card,show Fintype.card C ≠ 1 by omega]
  exact Prod.ext rfl t

theorem blank_positive (k : 2 ≤ Fintype.card C)
    (hl : ∀ c, 0 < plantedLetter C p c) (hz : 0 < Z p (Fintype.card C) d) :
    0 < (starDist hl hz).w (blankWord C d) := by
  simp only [starDist,starLaw,blank_absent,hard_card,ite_eq_left (by omega : 1 ≤ Fintype.card C)]
  exact div_pos (prod_pos fun _ _ => hl _) hz

end Response.Regular
