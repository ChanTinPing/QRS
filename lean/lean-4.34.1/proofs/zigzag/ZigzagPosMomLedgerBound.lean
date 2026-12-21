module

public import ZigzagPosMomLedgerCost
public import ZigzagPosMomLedgerValid
@[expose] public section

/-! Put the placement screen, the collision estimate and the graph
likelihood inequalities in the same deterministic envelope. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition
open Residue
open Hazard
variable {n c b k l f : ℕ} {V W : Block n} {P Q : Finset (Block n)}
  {Z : Finset (Label n (c+1))} {Y : Finset (Label n b)} {G : Graph n}
  {E F : ER.Edges n} {t u : EdgeField n} {η M : ℝ}

theorem Typical.union_cap (g : Typical G b) (e : (E.card:ℝ) ≤ forcedCap n b) :
    ((E ∪ Zigzag.holes (seen G b)).card:ℝ) ≤ holeCap n b := by
  exact (Nat.cast_le.mpr (card_union_le _ _)).trans
    (by rw [Nat.cast_add];exact add_le_add e g.holes)

theorem Admitted.union (p : Admitted Z V P k) (q : Admitted Z W Q l) :
    ((internal P ∪ internal Q).card:ℝ) ≤ forcedCap n (c+1) := by
  rw [forcedCap,two_mul]
  exact (Nat.cast_le.mpr (card_union_le _ _)).trans
    (by rw [Nat.cast_add];exact add_le_add p.forced q.forced)

theorem Admitted.edges (p : Admitted Z V P k) :
    ((internal P).card:ℝ) ≤ forcedCap n (c+1) := by simpa only [Finset.union_self] using p.union p

theorem Admitted.top (p : Admitted Z V P k) : (topBlocks P c).card ≤ n :=
  (card_filter_le _ _).trans ((mem_filter.mp p.part).2.1.le.trans p.count)

theorem Admitted.family (_p : Admitted Z V P k) :
    (topFamily P c (Zigzag.holes Z)).card ≤ (topBlocks P c).card := by
  refine card_le_card fun D h => ?_
  exact mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1⟩

theorem deficit_bound (h : Conditions n (c+1) η) (g : Typical G (c+1))
    (p : Admitted (seen G (c+1)) V P k) :
    let Y := seen G (c+1)
    deficit Y (topFamily P c (Zigzag.holes Y)) (internal P)
      (slotField V (internal P).card) (driftCap n) (extension n c (topBlocks P c).card)
      ≤ deficitCap n (c+1) := by
  intro Y
  have count : ((topBlocks P c).card:ℝ) ≤ n := Nat.cast_le.mpr p.top
  have cc : (c:ℝ) ≤ ((c+1:ℕ):ℝ) := by exact_mod_cast Nat.le_succ c
  have rn : 0 ≤ rowsCost Y (internal P \ Zigzag.holes Y) := rowCost_nn _ _
  have fa := field_cap (p.valid h).small (g.union_cap p.edges)
  have pr := principal_cap h ((Nat.cast_le.mpr (card_le_card sdiff_subset)).trans p.edges)
    (show rowsCost Y (internal P \ Zigzag.holes Y) ≤ 2*costLimit n by linarith only [rn,p.components.1])
  refine (lower_cost h.fits (p.valid h) p.family).trans ?_
  rw [deficitCap,unit_eq]
  have un : 0 ≤ starUnit c := by unfold starUnit;positivity
  have paid := p.components.2.2
  refine add_le_add (add_le_add (add_le_add (add_le_add fa pr) ?_) ?_) ?_
  · gcongr
  · gcongr
  · exact mul_le_mul_of_nonneg_left paid (by norm_num)

set_option maxHeartbeats 900000 in
theorem excess_bound (h : Conditions n (c+1) η) (g : Typical G (c+1))
    (p : Admitted (seen G (c+1)) V P k) (q : Admitted (seen G (c+1)) W Q l)
    {U : Finset (Block n)} {j : ℕ}
    (pack : Pack U ((internal P ∪ internal Q) \ Zigzag.holes (seen G (c+1))) c)
    (size : U.card ≤ 2*n) (diff : (j:ℝ)-U.card ≤ 2*(n:ℝ)^(0.4:ℝ)+M) :
    let Y := seen G (c+1)
    excess Y U (internal P ∪ internal Q)
      (fun e => slotField V (internal P).card e + slotField W (internal Q).card e)
      (driftCap n) (extension n c j) ≤ excessCap n (c+1) M := by
  intro Y
  let H := Zigzag.holes Y
  let E := internal P ∪ internal Q
  let F := E \ H
  let t := fun e => slotField V (internal P).card e + slotField W (internal Q).card e
  have eq : F = (internal P \ H) ∪ (internal Q \ H) := union_sdiff_distrib _ _ _
  have ef : (F.card:ℝ) ≤ forcedCap n (c+1) :=
    (Nat.cast_le.mpr (card_le_card sdiff_subset)).trans (p.union q)
  have full : ((F ∪ H).card:ℝ) ≤ holeCap n (c+1) := g.union_cap ef
  have rows : rowsCost Y F ≤ 2*costLimit n := by
    rw [eq,two_mul]
    exact (generic_union _ _ _).trans (add_le_add p.components.1 q.components.1)
  have active : activatedDirt Y F ≤ 2*costLimit n := by
    rw [eq,two_mul]
    exact (active_union _ _ _).trans (add_le_add p.components.2.1 q.components.2.1)
  have riskBound : (F.card:ℝ)*Uniform.intensity n (c+1) - Hazard.budget Y F ≤
      holeCap n (c+1)*(2*risk n (c+1)) := by
    have d : Disjoint F H := sdiff_disjoint
    rw [eq] at d
    have pay := budget_two p.part q.part sdiff_subset sdiff_subset p.count q.count
      h.large h.fits (Y:=Y) d
    rw [← eq] at pay
    exact (sub_le_iff_le_add'.mpr pay).trans
      (mul_le_mul_of_nonneg_right full (mul_nonneg (by norm_num) (risk_nn ..)))
  refine (upper_cost h.fits pack (driftCap_nn _) (union_subset (internal_legal P)
      (internal_legal Q)) t j).trans ?_
  unfold excessCap
  refine add_le_add (add_le_add (add_le_add (add_le_add
    (field_cap (p.add q h) (g.union_cap (p.union q)))
    (mul_le_mul_of_nonneg_left (principal_cap h ef rows) (by norm_num)))
    (mul_le_mul_of_nonneg_left riskBound (by norm_num))) ?_) (star_cap size diff full g.dirt)
  exact le_trans (mul_le_mul_of_nonneg_left active (by norm_num : (0:ℝ)≤2)) (by linarith)

#print axioms deficit_bound
#print axioms excess_bound

end Response.Zigzag.Replica.FibreRepair.Transition
