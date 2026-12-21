module

public import ZigzagCrossMassWindow
public import ZigzagLowRelativeSparse
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
@[expose] public section

/-! A switching comparison for local statistics on two different
residues. The tilt need only be controlled on permutations that move
the union of two small sets. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair
open Residue

variable {X : Type} [DecidableEq X] {V A B C : Finset X}

theorem local_switch (av : A ⊆ V) (bv : B ⊆ V) (e : A.card = B.card) :
    ∃ τ : Equiv.Perm V, (∀ v ∈ A, Slots.move τ v ∈ B) ∧
      ∀ v ∈ V, v ∉ A ∪ B → Slots.move τ v = v := by
  let U := {v : V // v.val ∈ A ∪ B}
  let f : A → U := fun a => ⟨⟨a.val,av a.property⟩,mem_union_left _ a.property⟩
  let g : A → U := fun a =>
    let b := (A.equivOfCardEq e) a
    ⟨⟨b.val,bv b.property⟩,mem_union_right _ b.property⟩
  have fi : Function.Injective f := by
    intro a b h
    exact Subtype.ext (congrArg (fun v : U => v.val.val) h)
  have gi : Function.Injective g := by
    intro a b h
    exact (A.equivOfCardEq e).injective (Subtype.ext (congrArg (fun v : U => v.val.val) h))
  obtain ⟨ρ,hρ⟩ := Equiv.Perm.exists_extending_pair f g fi gi
  let τ := Equiv.Perm.ofSubtype (p := fun v : V => v.val ∈ A ∪ B) ρ
  refine ⟨τ,?_,?_⟩
  · intro v h
    rw [Slots.on_set τ (av h)]
    unfold τ
    rw [Equiv.Perm.ofSubtype_apply_of_mem ρ (mem_union_left B h)]
    change (ρ (f ⟨v,h⟩)).val.val ∈ B
    rw [hρ]
    exact ((A.equivOfCardEq e) ⟨v,h⟩).property
  · intro v h n
    rw [Slots.on_set τ h]
    unfold τ
    rw [Equiv.Perm.ofSubtype_apply_of_not_mem ρ n]

theorem local_hits (V C : Finset X) (cv : C ⊆ V) (σ : Equiv.Perm V) (t : ℕ) :
    ((V.powersetCard t).filter (fun A => A.image (Slots.move σ) ⊆ C)).card =
      C.card.choose t := by
  let D := C.image (Slots.move σ.symm)
  have dv : D ⊆ V := by
    intro v h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact Slots.stable σ.symm (cv hx)
  have eq : (V.powersetCard t).filter (fun A => A.image (Slots.move σ) ⊆ C) =
      D.powersetCard t := by
    ext A
    simp only [mem_filter,mem_powersetCard]
    constructor
    · rintro ⟨⟨_,h⟩,k⟩
      exact ⟨fun v hv => mem_image.mpr ⟨_,k (mem_image_of_mem _ hv),Slots.move_back σ v⟩,h⟩
    · rintro ⟨ad,h⟩
      refine ⟨⟨ad.trans dv,h⟩,?_⟩
      intro y hy
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp (ad hv)
      rwa [show Slots.move σ (Slots.move σ.symm x) = x by
        simpa only [Equiv.symm_symm] using Slots.move_back σ.symm x]
  rw [eq,card_powersetCard]
  unfold D
  rw [card_image_of_injective _ (Slots.move σ.symm).injective]


def LocalControl (V : Finset X) (b : ℕ) (w : Equiv.Perm V → ℝ) (L : ℝ) :=
  ∀ (σ τ : Equiv.Perm V) (D : Finset X), D.card ≤ 2*b →
    (∀ v ∈ V, v ∉ D → Slots.move τ v = v) → L*w σ ≤ w (σ*τ)

theorem local_weighted_hit {w : Equiv.Perm V → ℝ} {L : ℝ} {b : ℕ}
    (cv : C ⊆ V) (av : A ⊆ V) (ab : A.card ≤ b)
    (wn : ∀ σ, 0 ≤ w σ) (control : LocalControl V b w L) :
    L*((C.card.choose A.card:ℝ)/V.card.choose A.card)*(∑ σ, w σ) ≤
      ∑ σ, if A.image (Slots.move σ) ⊆ C then w σ else 0 := by
  let H (B : Finset X) (σ : Equiv.Perm V) :=
    if B.image (Slots.move σ) ⊆ C then w σ else 0
  have one (B : Finset X) (h : B ∈ V.powersetCard A.card) :
      L*(∑ σ, H B σ) ≤ ∑ σ, H A σ := by
    obtain ⟨bv,he⟩ := mem_powersetCard.mp h
    obtain ⟨τ,hit,out⟩ := local_switch av bv he.symm
    have size : (A ∪ B).card ≤ 2*b := (card_union_le _ _).trans (by omega)
    rw [← Equiv.sum_comp (Equiv.mulRight τ) (H A),mul_sum]
    refine sum_le_sum fun σ _ => ?_
    change L*H B σ ≤ H A (σ*τ)
    unfold H
    split
    · rename_i hh
      have ha : A.image (Slots.move (σ*τ)) ⊆ C := by
        intro y hy
        obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
        have e : Slots.move (σ*τ) v = Slots.move σ (Slots.move τ v) := by
          rw [Slots.on_set _ (av hv),Slots.on_set σ (Slots.stable τ (av hv)),
            Equiv.Perm.mul_apply]
          exact congrArg (fun z : V => (σ z).val) (Subtype.ext (Slots.on_set τ (av hv)).symm)
        rw [e]
        exact hh (mem_image_of_mem _ (hit v hv))
      rw [ite_eq_left ha]
      exact control σ τ _ size out
    rw [mul_zero]
    split
    · exact wn _
    · rfl
  have all := sum_le_sum one
  rw [← mul_sum,sum_comm,sum_const,card_powersetCard,nsmul_eq_mul] at all
  have e (σ : Equiv.Perm V) :
      (∑ B ∈ V.powersetCard A.card, H B σ) = (C.card.choose A.card:ℝ)*w σ := by
    unfold H
    rw [← sum_filter,sum_const,nsmul_eq_mul,local_hits V C cv]
  simp_rw [e] at all
  rw [← mul_sum] at all
  have pos : (0:ℝ) < V.card.choose A.card := Nat.cast_pos.mpr (Nat.choose_pos (card_le_card av))
  refine (mul_le_mul_iff_right₀ pos).mp ?_
  refine le_trans (le_of_eq ?_) all
  field_simp

#print axioms local_weighted_hit

end Response.Zigzag.Replica.FibreRepair
