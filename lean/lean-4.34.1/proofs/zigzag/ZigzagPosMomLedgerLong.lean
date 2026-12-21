module

public import ZigzagPosMomLedgerCross
@[expose] public section

/-! In the long-overlap estimate the full forcing charge remains.
The power of two counts only common edges outside the observed holes. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition
open Residue
open Hazard
variable {n c b k l f : ℕ} {V W : Block n} {P Q : Finset (Block n)}
  {Z : Finset (Label n (c+1))} {Y : Finset (Label n b)} {G : Graph n}
  {E F : ER.Edges n} {t u : EdgeField n} {η M : ℝ}

theorem unshared_add (Y : Finset (Label n b)) (E F : ER.Edges n) :
    unshared Y E F + ((E ∩ F) \ Zigzag.holes Y).card = (F \ Zigzag.holes Y).card := by
  let A := F \ (E ∪ Zigzag.holes Y)
  let B := (E ∩ F) \ Zigzag.holes Y
  have e : A ∪ B = F \ Zigzag.holes Y := by
    ext i
    simp only [A,B,mem_union,mem_inter,Finset.mem_sdiff]; tauto
  have d : Disjoint A B := by
    apply disjoint_left.mpr
    intro i hi hj
    simp only [A,B,mem_union,mem_inter,Finset.mem_sdiff] at hi hj
    tauto
  exact (card_union_of_disjoint d).symm.trans (congrArg card e)

set_option maxHeartbeats 1000000 in
theorem long_bound (h : Conditions n (c+1) η) (g : Typical G (c+1))
    (q : Admitted (seen G (c+1)) W Q l) (E : ER.Edges n) :
    let Y := seen G (c+1)
    let F := internal Q
    (fibre Y).card * largeCost Y E F (drift (slotField W F.card))
      (exp (clipLog Y W Q)) ≤
      (2:ℝ)^((E ∩ F) \ Zigzag.holes Y).card *
        exp ((F.card:ℝ)*Uniform.intensity n (c+1)+(n:ℝ)^(0.21:ℝ)) := by
  intro Y F
  let t := slotField W F.card
  let L := clipLog Y W Q
  let U := topFamily Q c (Zigzag.holes Y)
  let j := (topBlocks Q c).card
  let B := lowerExponent Y U F t (driftCap n)
  let C := (F.card:ℝ)*Uniform.intensity n (c+1)+(n:ℝ)^(0.21:ℝ)
  have head : L-B ≤ ((F \ Zigzag.holes Y).card:ℝ)*log 2 + C := by
    have d : deficit Y U F t (driftCap n) (extension n c j) ≤ deficitCap n (c+1) :=
      deficit_bound h g q
    have m := mixed_cap Y F F (q.valid h).small (q.valid h).small
    have eq := cross_identity Y F F t t
    rw [Finset.union_self,common_eq,inter_self] at eq
    have cx : extension n c j ≤ (n:ℝ)*n*unitCap (c+1) := by
      rw [extension,unit_eq]
      apply mul_le_mul_of_nonneg_right _ (by unfold starUnit;positivity)
      refine le_trans (mul_le_mul_of_nonneg_left (sub_le_self _ (Nat.cast_nonneg _))
        (Nat.cast_nonneg _)) ?_
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr q.top) (by positivity)
    have κ := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr
      (show (F \ Zigzag.holes Y).card ≤ F.card by exact card_le_card sdiff_subset))
      (κ_nn n (c+1))
    have a := h.long
    unfold longSlack at a
    unfold deficit anchor at d
    dsimp only [L,clipLog,B,C,t,F] at *
    linarith only [a,cx,κ,d,m,eq]
  refine (relative_long (L:=L) (E:=E) (fibre_pos G (c+1)) ((q.valid h).lower g.ok)).trans ?_
  rw [div_le_iff₀ (by positivity)]
  refine (exp_le_exp.mpr head).trans_eq ?_
  rw [exp_add,exp_natCast_mul,exp_log (by norm_num : (0:ℝ)<2),← unshared_add Y E F,pow_add]
  unfold C
  ring

#print axioms long_bound

end Response.Zigzag.Replica.FibreRepair.Transition
