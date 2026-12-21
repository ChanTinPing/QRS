module

public import ZigzagRepairNextPins
@[expose] public section

/-! Conditional first moment of the holes with at least one free
endpoint, including the case of two prescribed vertices. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition

open Residue Hazard Slots
variable {n b k M : ℕ} {V S D T : Block n} {P : Finset (Block n)} {H : ER.Edges n}
  {τ σ : Equiv.Perm V} {d : ℝ} {e f : Pair n}


def hitEvent (D : Block n) (e : Pair n) (σ : Equiv.Perm V) :=
  e ∈ inside (land D σ)

def residualPrice (S : Block n) (τ : Equiv.Perm V) (D : Block n) (e : Pair n) (p : ℝ) :=
  p^2 + if ¬Disjoint (ends e) (pinned S τ D) then p else 0

theorem extra_one (hs : S ⊆ V) (τ : Equiv.Perm V) (dv : D ⊆ V) (cap : D.card ≤ b)
    (he : e ∈ inside V) (unfixed : e ∉ inside S) (hn : 0 < V.card-S.card) :
    (((optionsAt S τ).filter (hitEvent D e)).card:ℝ) ≤
      (V.card-S.card).factorial * residualPrice S τ D e (b/(↑(V.card-S.card):ℝ)) := by
  let U := ends e \ S
  have t : U ⊆ V := sdiff_subset.trans (end_sub he)
  have h := land_bound hs τ dv cap t disjoint_sdiff_self_right hn
  have sub : (optionsAt S τ).filter (hitEvent D e) ⊆
      (optionsAt S τ).filter (fun σ => U ⊆ land D σ) := by
    intro σ hσ
    obtain ⟨a,u⟩ := mem_filter.mp hσ
    exact mem_filter.mpr ⟨a,sdiff_subset.trans (end_sub u)⟩
  have p : 0 ≤ (b:ℝ)/(↑(V.card-S.card):ℝ) := by positivity
  by_cases free : Disjoint (ends e) S
  · have size : U.card = 2 := by
      rw [show U = ends e from sdiff_eq_self_of_disjoint free,end_size (inside_subset _ he)]
    rw [size] at h
    refine (Nat.cast_le.mpr (card_le_card sub)).trans (h.trans ?_)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    unfold residualPrice
    exact le_add_of_nonneg_right (by split <;> positivity)
  by_cases touch : ¬ Disjoint (ends e) (pinned S τ D)
  · have size : U.card = 1 := by
      have a : ¬ ends e ⊆ S := fun w => unfixed (Cover.mono_inside w (end_inside (inside_subset _ he)))
      have h₁ := card_pos.mpr (sdiff_nonempty.mpr a)
      have h₂ := card_pos.mpr (not_disjoint_iff_nonempty_inter.mp free)
      have z := card_sdiff_add_card_inter (ends e) S
      rw [end_size (inside_subset _ he)] at z
      unfold U; omega
    rw [size,pow_one] at h
    refine (Nat.cast_le.mpr (card_le_card sub)).trans (h.trans ?_)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [residualPrice,ite_eq_left touch]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have empty : (optionsAt S τ).filter (hitEvent D e) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun σ hσ => ?_
    obtain ⟨a,u⟩ := mem_filter.mp hσ
    apply touch
    rw [←pinned_stable (mem_filter.mp a).2]
    obtain ⟨x,hx,hy⟩ := not_disjoint_iff.mp free
    exact not_disjoint_iff.mpr ⟨x,hx,mem_inter.mpr ⟨hy,end_sub u hx⟩⟩
  rw [empty,card_empty,Nat.cast_zero,residualPrice,ite_eq_right touch]
  positivity

theorem extra_count (hs : S ⊆ V) (τ : Equiv.Perm V) (dv : D ⊆ V) (cap : D.card ≤ b)
    (hv : H ⊆ inside V) (hn : 0 < V.card-S.card) (hd : Degree H d) :
    let p := (b:ℝ)/(↑(V.card-S.card):ℝ)
    (∑ σ ∈ optionsAt S τ, ((holeColumn (H \ inside S) D σ).card:ℝ)) ≤
      (V.card-S.card).factorial * ((H.card:ℝ)*p^2 + (pinned S τ D).card*d*p) := by
  intro p
  let E := H \ inside S
  have pos : 0 ≤ p := by unfold p; positivity
  have u (σ : Equiv.Perm V) : (holeColumn E D σ).card =
      (E.filter fun e => hitEvent D e σ).card := by
    rw [holeColumn,inter_comm]
    exact congrArg Finset.card (by ext; rw [mem_inter,mem_filter]; rfl)
  have e : (∑ σ ∈ optionsAt S τ, ((holeColumn E D σ).card:ℝ)) =
      ∑ e ∈ E, (((optionsAt S τ).filter (hitEvent D e)).card:ℝ) := by
    simp_rw [u,←sum_boole]
    exact sum_comm
  rw [e]
  refine (sum_le_sum fun x hx => extra_one hs τ dv cap
    (hv (mem_sdiff.mp hx).1) (mem_sdiff.mp hx).2 hn).trans ?_
  rw [←mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  unfold residualPrice
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,←sum_filter,sum_const,nsmul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    (card_le_card (show E ⊆ H from sdiff_subset))) (by positivity))
    (mul_le_mul_of_nonneg_right (total_touched (hd.mono sdiff_subset) _) pos)

#print axioms extra_count
end Response.Zigzag.Replica.FibreRepair.Transition