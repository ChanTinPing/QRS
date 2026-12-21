module

public import ZigzagResidueTagCounts
public import ZigzagLowSameResidue
@[expose] public section

/-! Exact tag intensities for two distinct residues, including the
subtraction on the common residue where both exponents are present. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair
open Residue
variable {n b : ℕ}

def crossTag (V V' : Block n) (β : ℝ) (s : Label n b) :=
  residueTagProb V β s + residueTagProb V' β s

def crossProb (V V' : Block n) (β : ℝ) (s : Label n b) :=
  1-exp (-(crossTag V V' β s))

theorem crossProb_eq (V V' : Block n) (β : ℝ) (s : Label n b) :
    let z := 1-exp (-β)
    crossProb V V' β s = residueTagProb V z s + residueTagProb V' z s -
      residueTagProb (V ∩ V') (z^2) s := by
  intro z
  have he (U : Block n) : residueTagProb U z s = 1-exp (-residueTagProb U β s) := by
    unfold residueTagProb
    split <;> simp [z]
  rw [← residueTagProb_union,crossProb,crossTag,neg_add,exp_add,he,he]
  ring

theorem crossIntensity (V V' : Block n) (β : ℝ) :
    let z := 1-exp (-β)
    fairIntensity (b:=b) (crossProb V V' β) =
      z * expected V.card b + z * expected V'.card b - z^2 * expected (V ∩ V').card b := by
  intro z
  rw [← fairIntensity_residue,← fairIntensity_residue,← fairIntensity_residue]
  unfold fairIntensity fairTagged
  rw [← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro s _
  rw [crossProb_eq,sub_div,add_div]

def throughEdge (b : ℕ) (V : Block n) (z : ℝ) (e : Fin n × Fin n) :=
  if e ∈ inside V then z*((V.card-2).choose (b-2):ℝ)/(2:ℝ)^(b.choose 2) else 0

theorem crossIntensity_edge (V V' : Block n) (β : ℝ) (e : Fin n × Fin n) (hb : 2 ≤ b) :
    let z := 1-exp (-β)
    fairEdgeIntensity (b:=b) (crossProb V V' β) e =
      throughEdge b V z e + throughEdge b V' z e - throughEdge b (V ∩ V') (z^2) e := by
  intro z
  have hu (U : Block n) (p : ℝ) :
      throughEdge b U p e = fairEdgeIntensity (b:=b) (residueTagProb U p) e :=
    (fairEdgeIntensity_residue U p e hb).symm
  rw [hu,hu,hu]
  unfold fairEdgeIntensity fairTagged
  rw [← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro s _
  rw [crossProb_eq,sub_div,add_div]

def containedTop (P : Finset (Block n)) (V : Block n) (b : ℕ) :=
  (topBlocks P b).filter (· ⊆ V)

theorem forced_residue_sum (T : Finset (Label n b)) (V : Block n) (β : ℝ) :
    (∑ s ∈ T, residueTagProb V β s) =
      (((T.image Subtype.val).filter (· ⊆ V)).card:ℝ)*β := by
  unfold residueTagProb
  rw [← sum_filter,sum_const,nsmul_eq_mul,filter_image,card_image_of_injective _ Subtype.val_injective]

variable {P Q : Finset (Block n)} {V V' : Block n}

theorem crossTop_count (p : ∀ U ∈ P, U ⊆ V) (q : ∀ U ∈ Q, U ⊆ V') (b : ℕ) :
    (((topBlocks P b ∪ topBlocks Q b).filter (· ⊆ V)).card : ℝ) =
      ((topBlocks P b).card:ℝ) + (containedTop Q (V ∩ V') b).card -
        ((topBlocks P b ∩ topBlocks Q b).card:ℝ) := by
  have hp (U : Block n) (hu : U ∈ topBlocks P b) : U ⊆ V := p U (mem_filter.mp hu).1
  have hq (U : Block n) (hu : U ∈ topBlocks Q b) : U ⊆ V' := q U (mem_filter.mp hu).1
  have he : ((topBlocks Q b).filter (· ⊆ V)) = containedTop Q (V ∩ V') b := by
    ext U
    simp only [containedTop,mem_filter]
    exact ⟨fun h => ⟨h.1,subset_inter h.2 (hq U h.1)⟩,
      fun h => ⟨h.1,h.2.trans inter_subset_left⟩⟩
  have hg : topBlocks P b ∩ containedTop Q (V ∩ V') b = topBlocks P b ∩ topBlocks Q b := by
    rw [← he]
    ext U
    simp only [mem_inter,mem_filter]
    exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,hp U h.1⟩⟩
  rw [filter_union,filter_true_of_mem hp,he,eq_sub_iff_add_eq,← hg,← Nat.cast_add,
    card_union_add_card_inter,Nat.cast_add]

theorem forced_cross_sum (p : ∀ U ∈ P, U ⊆ V) (q : ∀ U ∈ Q, U ⊆ V')
    (pd : (P : Set (Block n)).PairwiseDisjoint id) (qd : (Q : Set (Block n)).PairwiseDisjoint id)
    (pc : ∀ D ∈ P, D.card ≤ b) (qc : ∀ D ∈ Q, D.card ≤ b) (hb : 2 ≤ b) (β : ℝ) :
    (∑ s ∈ forcedTags (internal P ∪ internal Q) (univ : Finset (Label n b))
      (fun s => inside s.val), crossTag V V' β s) =
      β*(((topBlocks P b).card:ℝ) + (topBlocks Q b).card + (containedTop P (V ∩ V') b).card +
        (containedTop Q (V ∩ V') b).card - 2*((topBlocks P b ∩ topBlocks Q b).card:ℝ)) := by
  have h := forcedTags_pair pd qd pc qc hb
  rw [filter_union] at h
  change (forcedTags (internal P ∪ internal Q) (univ : Finset (Label n b))
    (fun s => inside s.val)).image Subtype.val = topBlocks P b ∪ topBlocks Q b at h
  unfold crossTag
  rw [sum_add_distrib,forced_residue_sum,forced_residue_sum,h,crossTop_count p q,
    union_comm,crossTop_count q p,inter_comm V' V,inter_comm (topBlocks Q b)]
  ring

end Response.Zigzag.Replica.FibreRepair
