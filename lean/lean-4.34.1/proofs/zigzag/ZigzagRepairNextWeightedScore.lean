module

public import ZigzagRepairNextScoreTail
@[expose] public section

/-! Exponential concentration on the hole-biased placement law, with
holes held in their admissible range. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition

open Residue Hazard Slots
variable {n b k M : ℕ} {V S D T : Block n} {P : Finset (Block n)} {H : ER.Edges n}
  {τ σ : Equiv.Perm V} {d : ℝ} {e f : Pair n}


open Filter
open scoped Topology
variable {U : Block n} {T z : ℝ}

theorem weighted_score {u a : ℕ → ℕ} (h : Peak u a (4/3)) :
    ∀ᶠ i in atTop, ∀ (V U : Block (u i)) (P : Finset (Block (u i))) (H : ER.Edges (u i)) (k : ℕ),
      Placement V P H (a i) k → ∀ T : ℝ, 0 ≤ T → T ≤ (u i:ℝ)^(-0.95:ℝ) →
      weighted V P H (fun σ => exp (T * (((internal P).card:ℝ) * (inside (U∩V)).card /
        (inside V).card - (inside U ∩ internal (rename σ.symm P)).card))) ≤
        V.card.factorial * exp (mean V P H + 2*(u i:ℝ)^(-0.01:ℝ)) := by
  have n := OrderAt.base h.large
  have z := n.power 0.5
  have t := z.mul (n.power (-0.95))
  have q := n.power (-0.01)
  have c := OrderAt.fixed h.large (by norm_num : (0:ℝ)<2)
  have one := OrderAt.fixed h.large zero_lt_one
  have m := (t.mul ((c.mul h.small).mul h.small)).mul (t.mul (n.mul (h.small.nat 2)))
  have l := (((n.power 0.4).add m h.large).add (q.div c) h.large).add (one.div q) h.large
  have bound := l.smaller (z.mul (q.div c)) h.large (by norm_num [max_def])
  have ov := (overhead_rate h).smaller (q.div c) h.large (by norm_num)
  filter_upwards [wide h, h.big.eventually (eventually_ge_atTop 2),
    one.smaller z h.large (by norm_num), q.pos, ov, bound] with i w hb hz hp oh lim V U P H k p T tn up
  refine tilted_delta p (by exact_mod_cast hb) U w tn hz.le hp oh.le ?_
  apply le_trans _ lim.le
  unfold swingBound
  gcongr

#print axioms weighted_score
end Response.Zigzag.Replica.FibreRepair.Transition