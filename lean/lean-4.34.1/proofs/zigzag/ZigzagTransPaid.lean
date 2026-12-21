module

public import ZigzagTransSites
public import ZigzagTransShortCells
public import ZigzagRepairNextWeightedScore
@[expose] public section

/-! The normalized conditional placement law, and its
one-sided score bound after the one-hole tilt. -/
open Finset Real
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition
open Residue
variable {n b k : ℕ} {Y : Finset (Label n b)} {E F : ER.Edges n}
  {X : Graph n} {w : Graph n → ℝ}


open Hazard Slots
variable {V S D : Block n} {P : Finset (Block n)} {H : ER.Edges n}
  {τ σ : Equiv.Perm V} {m : ℕ}

variable {c j x f L : ℕ} {Z : Finset (Label n (c+1))} {Q : Finset (Block n)}
  {W : Block n} {η : ℝ}


def centered (V W : Block n) (x f : ℕ) := (localT x f)^2 * (inside (V ∩ W)).card

def score (P : Finset (Block n)) (W : Block n) (x f : ℕ) :=
  localT x f * (internal P ∩ inside W).card

def PaidScore (Z : Finset (Label n (c+1))) (V W : Block n)
    (P : Finset (Block n)) (x f : ℕ) (η : ℝ) :=
  (∑ σ ∈ sites Z V P, siteMass Z P σ *
    exp (centered V W x f - score (rename σ.symm P) W x f)) ≤ exp (2*η)

theorem mass_scale (h : Supports Z V P) (hs : exp (-η) ≤ 1-3*tolerance n) :
    totalMass V P (sector Z V) ≤ keptMass Z V P (sector Z V)*exp η := by
  rw [← div_le_iff₀ (exp_pos _),div_eq_mul_inv,← exp_neg,mul_comm]
  exact (mul_le_mul_of_nonneg_right hs (total_pos _ _ _).le).trans h

theorem site_eval (Z : Finset (Label n (c+1))) (V : Block n) (P : Finset (Block n))
    (Ω : Finset (Equiv.Perm V)) (F : Equiv.Perm V → ℝ) :
    (∑ σ ∈ Ω, siteMass Z P σ * F σ) =
      (∑ σ ∈ Ω, weight (sector Z V) P σ * F σ) / keptMass Z V P (sector Z V) := by
  simp only [siteMass,div_mul_eq_mul_div,← sum_div]

theorem score_convert (V W : Block n) (P : Finset (Block n)) (σ : Equiv.Perm V)
    (hx : V.card = x) (hf : (internal P).card = f) :
    centered V W x f - score (rename σ.symm P) W x f =
      localT x f * (((internal P).card:ℝ) * (inside (W∩V)).card /
        (inside V).card - (inside W ∩ internal (rename σ.symm P)).card) := by
  rw [centered,score,inter_comm W V,inter_comm (inside W),hf,inside_size V,hx]
  unfold localT
  have e : (ER.pairs x).card = x.choose 2 := by
    simpa only [inside,univ_product_univ,card_univ,Fintype.card_fin,ER.pairs] using inside_size (univ : Block x)
  rw [e]
  ring

theorem paid_score (h : Supports Z V P) (hs : exp (-η) ≤ 1-3*tolerance n)
    (ht : 3*tolerance n ≤ 1/2) (he : 2*tolerance n ≤ η)
    (hx : V.card = x) (hf : (internal P).card = f)
    (w : weighted V P (sector Z V) (fun σ => exp (localT x f *
      (((internal P).card:ℝ) * (inside (W∩V)).card / (inside V).card -
        (inside W ∩ internal (rename σ.symm P)).card))) ≤
      V.card.factorial * exp (mean V P (sector Z V) + 2*tolerance n)) :
    PaidScore Z V W P x f η := by
  unfold PaidScore
  rw [site_eval,div_le_iff₀ (h.positive ht)]
  simp_rw [score_convert V W P _ hx hf]
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun _ _ _ => by unfold weight; positivity) |>.trans w).trans ?_
  rw [exp_add,← mul_assoc]
  refine (mul_le_mul (mass_scale h hs) (exp_le_exp.mpr he)
    (exp_pos _).le (mul_nonneg (h.positive ht).le (exp_pos _).le)).trans_eq ?_
  rw [mul_assoc,← exp_add,← two_mul,mul_comm]
#print axioms paid_score

end Response.Zigzag.Replica.FibreRepair.Transition
end
