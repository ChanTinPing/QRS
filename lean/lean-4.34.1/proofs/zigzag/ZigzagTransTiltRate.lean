module

public import ZigzagTransTilt
public import ZigzagExclSingle
public import Response.Zigzag.Critical
@[expose] public section

/-! A uniform quantitative form of V (6). The exceptional event is
independent of the choice of field and residual vertex sets. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition
open Residue
variable {n b k : ℕ} {Y : Finset (Label n b)} {E F : ER.Edges n}
  {X : Graph n} {w : Graph n → ℝ}


open Hazard

def bound (n b : ℕ) :=
  let r := (n:ℝ)^(-(0.95:ℝ))
  let κ := coef n b
  let d := (n:ℝ)^(0.7:ℝ)
  let Q := (b:ℝ)^2
  let z := (expected n b + d)*Cover.subtotal n b 2 0 + Q*r*expected n b +
    (n:ℝ)^(1.36:ℝ)*Q*κ
  r*(3*(Q*z + (n:ℝ)^2*(2*κ^2) + 3*Q*d) + (n:ℝ)^2*(2*r*κ))

theorem bound_rate {u a : ℕ → ℕ} (h : Peak u a (4/3)) :
    OrderAt u (fun i => bound (u i) (a i)) (-(1/4)) := by
  have hn := OrderAt.base h.large
  have nn := hn.nat 2
  have r := hn.power (-0.95)
  have k := coef_rate h
  have d := hn.power 0.7
  have Q := h.small.nat 2
  have s := Cover.subtotal_rate h (by decide : 2 ≤ 3) (le_refl 0)
  have c := OrderAt.fixed h.large (by norm_num : (0:ℝ) < 2)
  have e := OrderAt.fixed h.large (by norm_num : (0:ℝ) < 3)
  have z := ((((h.amount.add d h.large).mul s).add ((Q.mul r).mul h.amount) h.large).add
    (((hn.power 1.36).mul Q).mul k) h.large)
  have x := (((Q.mul z).add (nn.mul (c.mul (k.nat 2))) h.large).add ((e.mul Q).mul d) h.large)
  have hh := r.mul ((e.mul x).add (nn.mul ((c.mul r).mul k)) h.large)
  convert hh using 1 <;> first | rfl | norm_num [max_def]

theorem bound_le (hb : 2 ≤ b) (hn : b ≤ n) (hs : 0 ≤ Cover.subtotal n b 2 0)
    (Y : Finset (Label n b)) (hy : (Y.card:ℝ) ≤ (n:ℝ)^(1.36:ℝ))
    (hd : dirt Y ≤ (n:ℝ)^(0.7:ℝ)) :
    tiltCost Y ((n:ℝ)^(-(0.95:ℝ))) ≤ bound n b := by
  have hq : (b.choose 2:ℝ) ≤ (b:ℝ)^2 := by exact_mod_cast Nat.choose_le_pow b 2
  have hp : ((ER.pairs n).card:ℝ) ≤ (n:ℝ)^2 := by
    have h : (ER.pairs n).card ≤ (univ : Finset (Fin n × Fin n)).card :=
      card_le_card (subset_univ _)
    rw [card_univ,Fintype.card_prod,Fintype.card_fin,← sq] at h
    exact_mod_cast h
  have hk := kappa_upper hn hb
  have hnκ : 0 ≤ Uniform.intensity n b := by unfold Uniform.intensity expected; positivity
  have hκ : 0 ≤ coef n b := by unfold coef expected; positivity
  have hv : 0 ≤ expected n b := by unfold expected; positivity
  have hh : ((Zigzag.holes Y).card:ℝ) ≤ (n:ℝ)^(1.36:ℝ)*(b:ℝ)^2 := by
    have h := Nat.cast_le (α := ℝ) |>.mpr (Laplace.holes_bound Y)
    push_cast at h
    exact h.trans (mul_le_mul_of_nonneg_right hy (sq_nonneg _))
  have dg : 0 ≤ dirt Y := sum_nonneg fun _ _ => dirty_nn _ _
  unfold tiltCost totalFee bound
  dsimp only
  gcongr
#print axioms bound_le

end Response.Zigzag.Replica.FibreRepair.Transition
end
