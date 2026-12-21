module

public import ZigzagRepairNextResidual
@[expose] public section

/-! Exact extraction of the common classes, followed by the
fixed-slot bound on the remaining intersections. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue Slots
variable {n b k : ℕ}

namespace Witness

variable {V : Block n} {P Q T : Finset (Block n)} {g m : ℕ} {D : ℝ}

theorem fixed_rename {σ τ : Equiv.Perm V} (fix : fixedSlots V (T.biUnion id) τ σ) :
    rename σ T = rename τ T := by
  unfold rename
  refine image_congr fun A ha => image_congr fun x hx => ?_
  exact fix x (mem_biUnion.mpr ⟨A,ha,hx⟩)

theorem remove_fixed {σ τ : Equiv.Perm V} (fix : fixedSlots V (T.biUnion id) τ σ) :
    rename σ.symm (Q \ rename τ T) = rename σ.symm Q \ T := by
  have e : rename σ.symm (rename τ T) = T := by rw [← fixed_rename fix,Slots.reverse]
  unfold rename at *
  rw [image_sdiff _ _ (block_inj σ.symm),e]

theorem split_overlap (P Q T : Finset (Block n)) :
    (internal P ∩ internal Q).card ≤ (internal T).card +
      (internal (P \ T) ∩ internal (Q \ T)).card := by
  have sub : internal P ∩ internal Q ⊆ internal T ∪ (internal (P \ T) ∩ internal (Q \ T)) := by
    intro e he
    obtain ⟨A,ha,hea⟩ := mem_biUnion.mp (mem_inter.mp he).1
    obtain ⟨B,hb,heb⟩ := mem_biUnion.mp (mem_inter.mp he).2
    by_cases pa : A ∈ T
    · exact mem_union_left _ (mem_biUnion.mpr ⟨A,pa,hea⟩)
    by_cases qb : B ∈ T
    · exact mem_union_left _ (mem_biUnion.mpr ⟨B,qb,heb⟩)
    exact mem_union_right _ (mem_inter.mpr
      ⟨mem_biUnion.mpr ⟨A,mem_sdiff.mpr ⟨ha,pa⟩,hea⟩,mem_biUnion.mpr ⟨B,mem_sdiff.mpr ⟨hb,qb⟩,heb⟩⟩)
  exact (card_le_card sub).trans (card_union_le _ _)

def slotExponent (b : ℕ) (D : ℝ) := 2*D^5*(b:ℝ)^2 + 4*D^5

set_option maxHeartbeats 850000 in
theorem large_fixed (p : Shape P b g) (q : Shape Q b g) (w : SlotScale b m D)
    (qv : ∀ A ∈ Q, A ⊆ V) (tp : T ⊆ P) (sv : T.biUnion id ⊆ V)
    (τ : Equiv.Perm V) (tq : rename τ T ⊆ Q)
    (Ω : Finset (Equiv.Perm V)) (fix : ∀ σ ∈ Ω, fixedSlots V (T.biUnion id) τ σ)
    (common : ∀ σ ∈ Ω, P ∩ rename σ.symm Q = T)
    (ok : ∀ σ ∈ Ω, Separated P (rename σ.symm Q) m D) :
    (∑ σ ∈ Ω, (2:ℝ)^(internal P ∩ internal (rename σ.symm Q)).card) ≤
      (2:ℝ)^(internal T).card * exp (slotExponent b D) * (V.card-(T.biUnion id).card).factorial := by
  let R := P \ T
  let C := Q \ rename τ T
  have rp : Shape R b g := p.sub sdiff_subset
  have cq : Shape C b g := q.sub sdiff_subset
  have cv : ∀ A ∈ C, A ⊆ V := fun A ha => qv _ (mem_sdiff.mp ha).1
  let rows := restrictRows V R
  let row (i : rows) := i.val
  let col (j : C) := j.val
  have rd := restrictRows_disjoint V R rp.dis
  let H (σ : Equiv.Perm V) := (2:ℝ)^cellPairCount ((crossCells V R C σ).filter (shortCell m))
  have hz : (∑ σ ∈ Ω, H σ) ≤ exp (4*D^5) * (V.card-(T.biUnion id).card).factorial := by
    refine short_average (row:=row) (col:=col) sv τ w
      (fun i j ne => rd i.property j.property (fun e => ne (Subtype.ext e)))
      (fun i j ne => cq.dis i.property j.property (fun e => ne (Subtype.ext e)))
      (fun i => restrictRows_card_le V R rp.cap _ i.property) (fun i => cq.cap _ i.property)
      ?_ ?_ Ω fix ?_
    · rw [Fintype.card_coe]; exact restricted_count p.dis tp sv
    · rw [Fintype.card_coe]; exact col_count q.dis qv τ tq
    intro σ _ c hc
    obtain ⟨A,ha,_,_,e⟩ := cell_in_pair V R C σ hc
    exact (off_union p.dis tp ha).mono_right (e.trans inter_subset_right)
  let K := (2:ℝ)^(internal T).card * exp (2*D^5*(b:ℝ)^2)
  have point (σ : Equiv.Perm V) (hs : σ ∈ Ω) :
      (2:ℝ)^(internal P ∩ internal (rename σ.symm Q)).card ≤ K*H σ := by
    have same : rename σ.symm C = rename σ.symm Q \ T := remove_fixed (fix σ hs)
    have d : debris R (rename σ.symm C) b m D := by
      obtain ⟨Z,size,loc⟩ := (ok σ hs).cover p (q.moved σ.symm)
      refine ⟨Z,size,?_⟩
      intro A ha U hu e
      rw [same] at hu
      obtain ⟨a,n⟩ := mem_sdiff.mp ha
      have q' := (mem_sdiff.mp hu).1
      rcases loc A a U q' e with eq|sub
      · subst U
        exact (n ((common σ hs) ▸ mem_inter.mpr ⟨a,q'⟩)).elim
      exact sub
    have edge := split_overlap (P:=P) (Q:=rename σ.symm Q) (T:=T)
    rw [← same] at edge
    refine (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) edge).trans ?_
    rw [pow_add]
    unfold K
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (debris.small σ d rp cq cv) (by positivity)
  refine (sum_le_sum point).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left hz (show 0 ≤ K by unfold K; positivity)).trans_eq ?_
  unfold K slotExponent
  rw [exp_add]
  ring

#print axioms large_fixed
end Witness

end Response.Zigzag.Replica.FibreRepair
