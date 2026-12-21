module

public import ZigzagPosMomLedgerWindow
@[expose] public section

/-! The graph-level screen is independent of the trial, placement
and the choice of the two fields. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition
open Residue
open Hazard
variable {n c b k l f : ℕ} {V W : Block n} {P Q : Finset (Block n)}
  {Z : Finset (Label n (c+1))} {Y : Finset (Label n b)} {G : Graph n}
  {E F : ER.Edges n} {t u : EdgeField n} {η M : ℝ}

theorem typical_rare {u a : ℕ → ℕ} (h : Peak u a (4/3)) :
    rare (u:=u) fun i => univ.filter (fun G : Graph (u i) => ¬ Typical G (a i)) := by
  have x := OrderAt.base h.large
  have hc := count_tail h (x.power 1.34) (by norm_num)
  have hd := dirt_rare h (by norm_num) le_rfl (by norm_num : 2*(4/3:ℝ)-2 < 0.7)
  have cap := ((x.power 1.34).mul (h.small.nat 2)).smaller
    (x.power 1.35) h.large (by norm_num)
  refine rare.sub ((rare_tilt h).add (hc.add hd)) ?_
  filter_upwards [cap] with i bound G hg
  by_contra ht
  simp only [mem_union,mem_filter,mem_univ,true_and,not_or,not_lt] at ht
  apply (mem_filter.mp hg).2
  refine ⟨ht.1,?_,ht.2.2⟩
  have he : ((Zigzag.holes (seen G (a i))).card:ℝ) ≤
      (count (a i) G:ℝ)*(a i:ℝ)^2 := by exact_mod_cast Laplace.holes_bound (seen G (a i))
  exact he.trans ((mul_le_mul_of_nonneg_right ht.2.1 (sq_nonneg _)).trans bound.le)

#print axioms typical_rare

end Response.Zigzag.Replica.FibreRepair.Transition
