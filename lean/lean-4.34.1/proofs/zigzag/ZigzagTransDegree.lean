module

public import ZigzagTransCompletion
public import Response.Zigzag.Tails
@[expose] public section

/-! The maximal hole-degree estimate requires only the existing
joint base payments. The moment generating function is evaluated
at log 2 by counting subfamilies through a vertex. -/
open Finset Real
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition

variable {n b k : ℕ} {Y : Finset (Label n b)} {E F : ER.Edges n}
  {X : Graph n} {w : Graph n → ℝ}


open Cover
variable {G : Graph n}

def load (b : ℕ) (G : Graph n) (x : Fin n) := (Cover.labels (bases b G) {x}).card

theorem degree_load (b : ℕ) (G : Graph n) (x : Fin n) :
    ((Zigzag.holes (seen G b)).filter (fun e => x ∈ Hazard.ends e)).card ≤
      load b G x * (b+1)^2 := by
  have sub : ((Zigzag.holes (seen G b)).filter (fun e => x ∈ Hazard.ends e)) ⊆
      (Cover.labels (bases b G) {x}).biUnion inside := by
    intro e he
    obtain ⟨he,hx⟩ := mem_filter.mp he
    obtain ⟨D,hd,h⟩ := mem_biUnion.mp ((base_covers b G).1 he)
    exact mem_biUnion.mpr ⟨D,mem_filter.mpr ⟨hd,singleton_subset_iff.mpr
      (Hazard.end_sub h hx)⟩,h⟩
  unfold load
  rw [← smul_eq_mul,← sum_const]
  refine (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum ?_))
  intro D hd
  rw [inside_size]
  have e := size_options (mem_base (mem_filter.mp hd).1).1
  exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) _)

theorem load_moment (n b : ℕ) (x : Fin n) :
    ∑ G ∈ (Cover.bad n b)ᶜ, (2:ℝ)^(load b G x) ≤
    Fintype.card (Graph n) * exp (intensity (menu n b) (p b) {x}) := by
  let B := Cover.labels (menu n b) {x}
  let A := (Cover.bad n b)ᶜ
  have ok (G : Graph n) (hg : G ∈ A) : Cover.limited (bases b G) := by
    by_contra hn
    exact mem_compl.mp hg (mem_filter.mpr ⟨mem_univ _,hn⟩)
  have single (G : Graph n) : (2:ℝ)^load b G x ≤
      ∑ R ∈ B.powerset, if R ⊆ bases b G then (1:ℝ) else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    have s : (Cover.labels (bases b G) {x}).powerset ⊆ B.powerset.filter (fun R => R ⊆ bases b G) := by
      intro R h
      have hR := mem_powerset.mp h
      refine mem_filter.mpr ⟨mem_powerset.mpr ?_,hR.trans (filter_subset _ _)⟩
      intro U hu
      obtain ⟨ha,hb⟩ := mem_filter.mp (hR hu)
      exact mem_filter.mpr ⟨(mem_base ha).1,hb⟩
    have hs := card_le_card s
    rw [card_powerset] at hs
    exact_mod_cast hs
  have prod : (∏ U ∈ B, (1 + p b U)) ≤ exp (intensity (menu n b) (p b) {x}) := by
    rw [intensity,exp_sum]
    exact prod_le_prod₀ (fun U _ => add_nonneg zero_le_one (p_nn _ _))
      (fun U _ => by rw [add_comm]; exact add_one_le_exp _)
  refine (sum_le_sum fun G _ => single G).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left prod (by positivity)))
  rw [sum_comm]
  simp_rw [add_comm (1:ℝ)]
  rw [prod_add,mul_sum]
  apply sum_le_sum
  intro R _
  rw [prod_const_one,mul_one,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have hm := base_moment A b ok R Subtype.val Subtype.val_injective
  rw [← prod_attach]
  refine le_trans ?_ hm
  unfold Residue.tally
  rw [Nat.cast_le]
  exact card_le_card fun G hg => (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ G).mpr ⟨(mem_filter.mp hg).1,
    fun i => (mem_filter.mp hg).2 i.property⟩
#print axioms load_moment

end Response.Zigzag.Replica.FibreRepair.Transition
end
