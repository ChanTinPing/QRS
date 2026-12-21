module

public import ZigzagPosMomLocal
@[expose] public section

/-! Negative local score averaged over actual placements. No tail
bound for exceptional local counts is needed. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair
open Residue

variable {n b : ℕ} {P : Finset (Block n)} {V C : Block n}

def localScore (P : Finset (Block n)) (C : Block n) (b : ℕ) (T β : ℝ) :=
  T*(internal P ∩ inside C).card + β*(containedTop P C b).card

def localSwing (b : ℕ) (T β : ℝ) := T*(2*b*b:ℝ) + β*(2*b:ℝ)

theorem local_inputs (pv : ∀ D ∈ P, D ⊆ V) (b : ℕ) :
    (∀ e ∈ internal P, Hazard.ends e ⊆ V) ∧ (∀ D ∈ topBlocks P b, id D ⊆ V) := by
  refine ⟨?_,fun D h => pv D (mem_filter.mp h).1⟩
  intro e he
  obtain ⟨D,hD,h⟩ := mem_biUnion.mp he
  exact (Hazard.end_sub h).trans (pv _ hD)

theorem local_variation (C : Block n) (pv : ∀ D ∈ P, D ⊆ V)
    (pd : (P : Set (Block n)).PairwiseDisjoint id) (cap : ∀ D ∈ P, D.card ≤ b)
    {T β : ℝ} (tn : 0 ≤ T) (bn : 0 ≤ β) :
    LocalVariation V b (fun σ => localScore (Slots.rename σ P) C b T β) (localSwing b T β) := by
  obtain ⟨ev,tv⟩ := local_inputs pv b
  have deg (v : Fin n) : ((topBlocks P b).filter (fun D => v ∈ id D)).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro A hA B hB
    obtain ⟨a,va⟩ := mem_filter.mp hA
    obtain ⟨c,vc⟩ := mem_filter.mp hB
    exact of_not_not (fun ne => disjoint_left.mp (pd (mem_filter.mp a).1 (mem_filter.mp c).1 ne) va vc)
  intro σ τ D size fix
  have e := (slotHits_switch (internal P) Hazard.ends ev C σ τ D fix b
    (internal_degree_bound pd cap)).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ size) _)
  have t := (slotHits_switch (topBlocks P b) id tv C σ τ D fix 1 deg).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ size) _)
  rw [mul_one] at t
  have e' := Nat.cast_le (α:=ℝ) |>.mpr e
  have t' := Nat.cast_le (α:=ℝ) |>.mpr t
  push_cast at e' t'
  rw [slotHits_top,slotHits_top] at t'
  rw [slotHits_edges _ pd,slotHits_edges _ pd] at e'
  unfold localScore localSwing
  linarith only [mul_le_mul_of_nonneg_left e' tn,mul_le_mul_of_nonneg_left t' bn]

def localBench (x c b f k : ℕ) (T β : ℝ) :=
  T*((f:ℝ)*((c.choose 2:ℝ)/x.choose 2)) + β*((k:ℝ)*((c.choose b:ℝ)/x.choose b))

theorem localScore_exp_bound (cv : C ⊆ V) (pv : ∀ D ∈ P, D ⊆ V)
    (pd : (P : Set (Block n)).PairwiseDisjoint id) (cap : ∀ D ∈ P, D.card ≤ b)
    (hb : 2 ≤ b) {T β : ℝ} (tn : 0 ≤ T) (bn : 0 ≤ β) :
    let μ := localBench V.card C.card b (internal P).card (topBlocks P b).card T β
    (∑ σ : Equiv.Perm V, exp (μ-localScore (Slots.rename σ P) C b T β)) ≤
      exp (localSwing b T β * μ)*V.card.factorial := by
  intro μ
  let F (σ : Equiv.Perm V) := localScore (Slots.rename σ P) C b T β
  let δ := localSwing b T β
  have dn : 0 ≤ δ := by unfold δ localSwing; positivity
  have mn : 0 ≤ μ := by unfold μ localBench; positivity
  have dv := local_variation C pv pd cap tn bn
  have slope (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      exp (-δ)*μ*(∑ σ, exp (-t*F σ)) ≤ ∑ σ, F σ*exp (-t*F σ) := by
    let w (σ : Equiv.Perm V) := exp (-t*F σ)
    have ctr : LocalControl V b w (exp (-δ)) := local_exp_control dv dn ht
    have wn (σ : Equiv.Perm V) : 0 ≤ w σ := (exp_pos _).le
    obtain ⟨ev,tv⟩ := local_inputs pv b
    have e := local_count_moment cv (internal P) Hazard.ends ev
      (fun e h => Hazard.end_size (internal_legal P h)) hb wn ctr
    have a := local_count_moment cv (topBlocks P b) id tv
      (fun D h => (mem_filter.mp h).2) (le_refl b) wn ctr
    have f (σ : Equiv.Perm V) : F σ*exp (-t*F σ) =
        T*((slotHits (internal P) Hazard.ends C σ:ℝ)*w σ) +
        β*((slotHits (topBlocks P b) id C σ:ℝ)*w σ) := by
      rw [slotHits_edges _ pd,slotHits_top]
      unfold w F localScore
      ring
    simp_rw [f]
    rw [sum_add_distrib,← mul_sum,← mul_sum]
    refine le_trans (le_of_eq ?_) (add_le_add (mul_le_mul_of_nonneg_left e tn)
      (mul_le_mul_of_nonneg_left a bn))
    unfold μ localBench w
    ring
  have s := local_laplace F μ (exp (-δ)) slope
  rw [Fintype.card_perm,Fintype.card_coe] at s
  exact s.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (tag_discount (le_refl δ)) mn)) (by positivity))

#print axioms localScore_exp_bound

end Response.Zigzag.Replica.FibreRepair
