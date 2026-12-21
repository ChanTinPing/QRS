module

public import ZigzagTransCylinder
@[expose] public section
open Finset Real
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition
open Residue
variable {n b k : ℕ} {Y : Finset (Label n b)} {E F : ER.Edges n}
  {X : Graph n} {w : Graph n → ℝ}


open Hazard Slots
variable {V S D : Block n} {P : Finset (Block n)} {H : ER.Edges n}
  {τ σ : Equiv.Perm V} {m : ℕ}


def light (U : Block n) (P : Finset (Block n)) (b : ℕ) :=
  ∀ D ∈ P, (D ∩ U).card < b-1

theorem fixed_column (hp : P ∈ parts V b k) {U : Block n}
    (h : fixedSlots V (U ∩ V) τ σ) (hd : D ∈ P) :
    D.image (move σ.symm) ∩ U = D.image (move τ.symm) ∩ U := by
  have sv : D ⊆ V := mem_powerset.mp (mem_filter.mp
    (mem_powerset.mp (mem_filter.mp hp).1 hd)).1
  have eq (ξ : Equiv.Perm V) (x : Fin n) : x ∈ D.image (move ξ.symm) ↔ move ξ x ∈ D := by
    constructor
    · intro h
      exact (allows ξ D {x}).mpr (singleton_subset_iff.mpr h) _ (mem_singleton_self _)
    intro h
    exact mem_image.mpr ⟨_,h,move_back ξ x⟩
  have sub (ξ : Equiv.Perm V) (x : Fin n) (h : x ∈ D.image (move ξ.symm)) : x ∈ V := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    exact stable ξ.symm (sv hy)
  ext x
  rw [mem_inter,mem_inter]
  constructor
  · intro a
    refine ⟨(eq τ x).mpr ?_,a.2⟩
    rw [← h x (mem_inter.mpr ⟨a.2,sub σ x a.1⟩)]
    exact (eq σ x).mp a.1
  intro a
  refine ⟨(eq σ x).mpr ?_,a.2⟩
  rw [h x (mem_inter.mpr ⟨a.2,sub τ x a.1⟩)]
  exact (eq τ x).mp a.1

theorem fixed_light (hp : P ∈ parts V b k) {U : Block n}
    (h : fixedSlots V (U ∩ V) τ σ) :
    light U (rename σ.symm P) b ↔ light U (rename τ.symm P) b := by
  constructor
  · intro hσ D hd
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hd
    rw [← fixed_column hp h ha]
    exact hσ _ (mem_image_of_mem _ ha)
  intro hτ D hd
  obtain ⟨A,ha,rfl⟩ := mem_image.mp hd
  rw [fixed_column hp h ha]
  exact hτ _ (mem_image_of_mem _ ha)

def bonus (H : ER.Edges n) (P : Finset (Block n)) (U : Block n) (σ : Equiv.Perm V) :=
  (2:ℝ)^(patchInside U P σ \ H).card

def localized (V U : Block n) (P : Finset (Block n)) (H : ER.Edges n)
    (q : Equiv.Perm V → Prop) :=
  weighted V P H (fun σ => if q σ then bonus H P U σ else 0)

theorem localized_upper (w : Wide n) (p : Placement V P H b k)
    {U : Block n} (sz : (U.card:ℝ) ≤ (n:ℝ)^(0.45:ℝ)) (q : Equiv.Perm V → Prop)
    (fixed : ∀ τ σ, fixedSlots V (U ∩ V) τ σ → (q σ ↔ q τ)) :
    localized V U P H q ≤ exp (mean V P H+overhead n b) *
      ∑ σ ∈ univ.filter q, (2:ℝ)^internalCount U P σ := by
  have s : ((U ∩ V).card:ℝ) ≤ (n:ℝ)^(0.45:ℝ) :=
    (Nat.cast_le.mpr (card_le_card inter_subset_left)).trans sz
  refine (cylinder w p inter_subset_right s (fun σ => if q σ then bonus H P U σ else 0) ?_ ?_).trans_eq ?_
  · intro σ
    unfold bonus; split <;> positivity
  · intro τ σ h
    by_cases hh : q σ
    · rw [ite_eq_left hh,ite_eq_left ((fixed τ σ h).mp hh),bonus,bonus,patch_fixed p.part h]
    rw [ite_eq_right hh,ite_eq_right (fun a => hh ((fixed τ σ h).mpr a))]
  · rw [sum_filter]
    congr 1
    apply sum_congr rfl
    intro σ _
    by_cases h : q σ
    · rw [ite_eq_left h,ite_eq_left h,bonus,mul_comm,← pow_add,patch_count p.part]
    rw [ite_eq_right h,ite_eq_right h,mul_zero]
#print axioms localized_upper

end Response.Zigzag.Replica.FibreRepair.Transition
end
