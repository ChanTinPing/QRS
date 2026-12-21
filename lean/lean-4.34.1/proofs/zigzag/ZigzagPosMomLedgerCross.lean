module

public import ZigzagPosMomLedgerMixed
public import ZigzagPosMomLedgerBound
@[expose] public section

/-! Precision version of the common-edge correction. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition
open Residue
open Hazard
variable {n c b k l f : ℕ} {V W : Block n} {P Q : Finset (Block n)}
  {Z : Finset (Label n (c+1))} {Y : Finset (Label n b)} {G : Graph n}
  {E F : ER.Edges n} {t u : EdgeField n} {η M : ℝ}

theorem holeLimit_cap (n : ℕ) : (holeLimit n:ℝ) ≤ (n:ℝ)^(0.4:ℝ) :=
  by simpa only [holeLimit,show (0.40:ℝ)=0.4 by norm_num] using Nat.floor_le (show 0 ≤ (n:ℝ)^(0.4:ℝ) by positivity)

theorem placement_correction (h : Conditions n (c+1) η) (p : Admitted Z V P k)
    (q : Admitted Z W Q l) (size : V.card = W.card) (same : (internal P).card = (internal Q).card)
    (common : ((internal P ∩ internal Q).card:ℝ) ≤ bandCap n (c+1)) :
    let T := localT V.card (internal P).card
    correction Z (internal P) (internal Q) (slotField V (internal P).card)
        (slotField W (internal Q).card) ≤
      T^2 * (inside (V ∩ W)).card - T*(internal P ∩ inside W).card - T*(internal Q ∩ inside V).card +
        driftCap n*(bandCap n (c+1)+(n:ℝ)^(0.4:ℝ)) := by
  intro T
  let F := internal P
  let E := internal Q
  let H := Zigzag.holes Z
  have hyp := (Nat.cast_le.mpr p.meet).trans (holeLimit_cap n)
  have hyq := (Nat.cast_le.mpr q.meet).trans (holeLimit_cap n)
  have equal : localT W.card E.card = T := by unfold E T;rw [size,same]
  have a := subcharge V F.card F E H
  have d := subcharge W E.card E F H
  rw [equal,inter_comm E F] at d
  have A : 2*T * (((F ∩ E).card:ℝ) + (E ∩ H).card) ≤
      driftCap n*(bandCap n (c+1)+(n:ℝ)^(0.4:ℝ)) := by
    have u : 2*T ≤ driftCap n := by
      unfold T;linarith only [p.slope h,localT_nonneg V.card (internal P).card]
    exact mul_le_mul u (add_le_add common hyq) (by positivity) (driftCap_nn _)
  have D : 2*T * (((F ∩ E).card:ℝ) + (F ∩ H).card) ≤
      driftCap n*(bandCap n (c+1)+(n:ℝ)^(0.4:ℝ)) := by
    have u : 2*T ≤ driftCap n := by
      unfold T;linarith only [p.slope h,localT_nonneg V.card (internal P).card]
    exact mul_le_mul u (add_le_add common hyp) (by positivity) (driftCap_nn _)
  rw [correction,product_eq,show localT W.card (internal Q).card = T from equal]
  dsimp only [T,F,E,H] at *
  linarith only [a,d,A,D]

#print axioms placement_correction

end Response.Zigzag.Replica.FibreRepair.Transition
