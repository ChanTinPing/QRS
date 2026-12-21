module

public import ZigzagPosMomLedgerCross
public import ZigzagRepairNextCrossPack
@[expose] public section

/-! Short-overlap graph bounds for both occupancy regimes. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition
open Residue
open Hazard
variable {n c b k l f : ℕ} {V W : Block n} {P Q : Finset (Block n)}
  {Z : Finset (Label n (c+1))} {Y : Finset (Label n b)} {G : Graph n}
  {E F : ER.Edges n} {t u : EdgeField n} {η M : ℝ}

set_option maxHeartbeats 1200000 in
theorem short_bound (h : Conditions n (c+1) η) (g : Typical G (c+1))
    (p : Admitted (seen G (c+1)) V P k) (q : Admitted (seen G (c+1)) W Q l)
    (common : ((internal P ∩ internal Q).card:ℝ) ≤ M) :
    let Y := seen G (c+1)
    let E := internal P
    let F := internal Q
    let t := slotField V E.card
    let u := slotField W F.card
    (fibre Y).card * ratio Y E F (drift t) (drift u) ≤
      (2:ℝ)^((E ∩ F) \ Zigzag.holes Y).card *
      exp (correction Y E F t u + M*coef n (c+1) +
        deficitCap n (c+1) + deficitCap n (c+1) + excessCap n (c+1) M) := by
  intro Y E F t u
  let i := (topBlocks P c).card
  let j := (topBlocks Q c).card
  obtain ⟨U,pack,size,near⟩ := cross_pack p.part q.part (by have := h.large;omega)
    p.count q.count p.meet q.meet (le_refl _)
  have diff : ((i+j:ℕ):ℝ)-U.card ≤ 2*(n:ℝ)^(0.4:ℝ)+M := by
    have z : ((i+j:ℕ):ℝ) ≤ U.card+(2*(holeLimit n:ℝ)+(E ∩ F).card) := by exact_mod_cast near
    unfold E F at z
    linarith only [z,holeLimit_cap n,common]
  have extra := excess_bound h g p q pack size diff
  have add : extension n c (i+j) = extension n c i + extension n c j := by
    unfold extension
    rw [Nat.cast_add];ring
  rw [add] at extra
  have share : (((E ∩ F) \ Zigzag.holes Y).card:ℝ) ≤ M :=
    (Nat.cast_le.mpr (card_le_card sdiff_subset)).trans common
  have mh := mul_le_mul share (κ_bound h) (κ_nn _ _) ((Nat.cast_nonneg _).trans share)
  have a := short_graph g.ok h.fits (p.valid h) (q.valid h) (p.add q h) pack
    (extension n c i) (extension n c j)
  dsimp only at a
  rw [common_eq] at a
  refine a.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity))
  exact add_le_add (add_le_add (add_le_add (add_le_add le_rfl mh)
    (deficit_bound h g p)) (deficit_bound h g q)) extra

theorem short_small (h : Conditions n (c+1) η) (g : Typical G (c+1))
    (p : Admitted (seen G (c+1)) V P k) (q : Admitted (seen G (c+1)) W Q l)
    (size : V.card = W.card) (same : (internal P).card = (internal Q).card)
    (common : ((internal P ∩ internal Q).card:ℝ) ≤ bandCap n (c+1)) :
    let Y := seen G (c+1)
    let E := internal P
    let F := internal Q
    let T := localT V.card E.card
    (fibre Y).card * ratio Y E F (drift (slotField V E.card)) (drift (slotField W F.card)) ≤
      (2:ℝ)^((E ∩ F) \ Zigzag.holes Y).card *
        exp (T^2*(inside (V ∩ W)).card - T*(E ∩ inside W).card - T*(F ∩ inside V).card + η) := by
  intro Y E F T
  refine (short_bound h g p q common).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity))
  have a := placement_correction h p q size same common
  have b := h.short
  unfold smallSlack at b
  dsimp only [Y,E,F,T] at *
  linarith only [a,b]

theorem short_big (h : Conditions n (c+1) η) (g : Typical G (c+1))
    (p : Admitted (seen G (c+1)) V P k) (q : Admitted (seen G (c+1)) W Q l) :
    let Y := seen G (c+1)
    let E := internal P
    let F := internal Q
    (fibre Y).card * ratio Y E F (drift (slotField V E.card)) (drift (slotField W F.card)) ≤
      (2:ℝ)^(E ∩ F).card * exp ((n:ℝ)^(0.35:ℝ)) := by
  intro Y E F
  have bound : ((E ∩ F).card:ℝ) ≤ forcedCap n (c+1) :=
    (Nat.cast_le.mpr (card_le_card inter_subset_left)).trans p.edges
  refine (short_bound h g p q bound).trans (mul_le_mul
    (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (card_le_card sdiff_subset))
    (exp_le_exp.mpr ?_) (exp_pos _).le (by positivity))
  refine le_trans ?_ h.big
  unfold bigSlack
  exact add_le_add (add_le_add (add_le_add (add_le_add
    (mixed_cap _ _ _ (p.valid h).small (q.valid h).small) le_rfl) le_rfl) le_rfl) le_rfl

#print axioms short_small
#print axioms short_big

end Response.Zigzag.Replica.FibreRepair.Transition
