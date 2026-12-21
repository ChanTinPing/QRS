module

public import ZigzagTransPrescribed
@[expose] public section

/-! Fixed-slot probabilities for a single prescribed column. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition

open Residue Hazard Slots
variable {n b k M : ℕ} {V S D T : Block n} {P : Finset (Block n)} {H : ER.Edges n}
  {τ σ : Equiv.Perm V} {d : ℝ} {e f : Pair n}


def pinned (S : Block n) (τ : Equiv.Perm V) (D : Block n) :=
  S ∩ D.image (move τ.symm)
def optionsAt (S : Block n) (τ : Equiv.Perm V) := univ.filter (fixedSlots V S τ)
def land (D : Block n) (σ : Equiv.Perm V) := D.image (move σ.symm)
def holeColumn (H : ER.Edges n) (D : Block n) (σ : Equiv.Perm V) :=
  inside (land D σ) ∩ H

theorem pinned_stable (fix : fixedSlots V S τ σ) (D : Block n) :
    S ∩ land D σ = pinned S τ D := by
  ext x
  have e (ρ : Equiv.Perm V) : x ∈ land D ρ ↔ move ρ x ∈ D := by
    rw [←singleton_subset_iff,land,←allows]
    simp only [allow,mem_singleton,forall_eq]
  rw [mem_inter,pinned,mem_inter]
  exact and_congr_right fun h => (e σ).trans (by rw [fix x h]; exact (e τ).symm)

private theorem filtered {α : Type} {p : α → Prop} {h : DecidablePred p} {s : Finset α} {a : α}
    (ha : a ∈ s) (pa : p a) : a ∈ @Finset.filter _ p h s := mem_filter.mpr ⟨ha,pa⟩

theorem land_bound (hs : S ⊆ V) (τ : Equiv.Perm V) (dv : D ⊆ V) (cap : D.card ≤ b)
    (tv : T ⊆ V) (st : Disjoint S T) (hn : 0 < V.card-S.card) :
    (((optionsAt S τ).filter (fun σ => T ⊆ land D σ)).card:ℝ) ≤
      (V.card-S.card).factorial * ((b:ℝ)/(↑(V.card-S.card):ℝ))^T.card := by
  let U := availableSlots V S D τ
  have count : ((optionsAt S τ).filter (fun σ => T ⊆ land D σ)).card ≤
      U.card.descFactorial T.card * (V.card-S.card-T.card).factorial := by
    refine le_trans (card_le_card ?_) (fixedSlots_extension_count V S T D τ hs tv st)
    intro σ h
    obtain ⟨m,e⟩ := mem_filter.mp h
    apply filtered (mem_univ _)
    exact ⟨(mem_filter.mp m).2,(allows _ _ _).mpr e⟩
  have u : U ⊆ V \ S.image (move τ) := sdiff_subset_sdiff dv (Subset.refl _)
  have sub : S.image (move τ) ⊆ V := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    exact stable τ (hs ha)
  have le := card_le_card u
  rw [card_sdiff_of_subset sub,card_image_of_injective _ (move τ).injective] at le
  have sub' : T ⊆ V \ S := fun _ h => mem_sdiff.mpr ⟨tv h,fun x => disjoint_left.mp st x h⟩
  have z := card_le_card sub'
  rw [card_sdiff_of_subset hs] at z
  have h := slotFactorial_ratio hn le z
  refine (Nat.cast_le.mpr count).trans ?_
  rw [Nat.cast_mul,mul_comm ((V.card-S.card).factorial:ℝ),←div_le_iff₀ (by positivity)]
  exact h.trans (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr ((card_le_card
      (show U ⊆ D from sdiff_subset)).trans cap)) (by positivity)) _)

theorem pin_few (hp : P ∈ parts V b k) (S : Block n) (τ : Equiv.Perm V) :
    ((univ : Finset P).filter (fun D => (pinned S τ D.val).Nonempty)).card ≤ S.card := by
  let L := (univ : Finset P).filter (fun D => (pinned S τ D.val).Nonempty)
  let f (D : P) := pinned S τ D.val
  have dis : (L : Set P).PairwiseDisjoint f := by
    intro i _ j _ ne
    refine disjoint_left.mpr fun x hx hy => ?_
    obtain ⟨u,hu,e⟩ := mem_image.mp (mem_inter.mp hx).2
    obtain ⟨v,hv,e'⟩ := mem_image.mp (mem_inter.mp hy).2
    exact disjoint_left.mp (separate_columns hp ne) hu
      (((move τ.symm).injective (e.trans e'.symm)).symm ▸ hv)
  have l : L.biUnion f ⊆ S := biUnion_subset.mpr fun _ _ => inter_subset_left
  have e := card_le_card l
  rw [card_biUnion dis] at e
  refine le_trans ?_ e
  have u : ∑ _ ∈ L, 1 ≤ ∑ i ∈ L, (f i).card :=
    sum_le_sum fun _ h => card_pos.mpr (mem_filter.mp h).2
  simpa only [sum_const,Nat.nsmul_eq_mul,mul_one] using u

#print axioms land_bound
#print axioms pin_few
end Response.Zigzag.Replica.FibreRepair.Transition