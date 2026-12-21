module

public import ZigzagResidueTagPair
@[expose] public section

/-! Edge contributions to the logarithm of a two-residue expectation.
The shared-edge count is kept explicit, with no sparsity hypothesis. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair
open Residue
variable {n b : ℕ}

section Edge
variable {ι : Type*} [DecidableEq ι] {E F A B D : Finset ι}

def patch (A : Finset ι) (t : ℝ) (e : ι) := if e ∈ A then t else 0

def jointField (A B : Finset ι) (t u : ℝ) (e : ι) :=
  patch A t e + patch B t e - patch (A ∩ B) u e

theorem sum_patch (D A : Finset ι) (t : ℝ) :
    ∑ e ∈ D, patch A t e = ((D ∩ A).card:ℝ) * t := by
  unfold patch
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  congr 2

theorem sum_patch_subset (h : A ⊆ D) (t : ℝ) :
    ∑ e ∈ D, patch A t e = (A.card:ℝ) * t := by
  rw [sum_patch,inter_eq_right.mpr h]

theorem joint_square (hA : A ⊆ D) (hB : B ⊆ D) (t u : ℝ) :
    (∑ e ∈ D, (2*jointField A B t u e)^2)/8 =
      ((A.card:ℝ)+B.card)*t^2/2 + ((A ∩ B).card:ℝ)*(t^2-2*t*u+u^2/2) := by
  have hh (e : ι) : (2*jointField A B t u e)^2 =
      patch A (4*t^2) e + patch B (4*t^2) e + patch (A ∩ B) (8*t^2-16*t*u+4*u^2) e := by
    by_cases ha : e ∈ A <;> by_cases hb : e ∈ B <;>
      simp [jointField,patch,ha,hb] <;> ring
  simp_rw [hh]
  rw [sum_add_distrib,sum_add_distrib,sum_patch_subset hA,sum_patch_subset hB,
    sum_patch_subset (inter_subset_left.trans hA)]
  ring

theorem overlap_union (hE : E ⊆ A) (hF : F ⊆ B) :
    ((E ∪ F) ∩ A ∩ B).card + (E ∩ F).card = (E ∩ B).card + (F ∩ A).card := by
  have he : (E ∪ F) ∩ A ∩ B = (E ∩ B) ∪ (F ∩ A) := by
    ext e
    simp only [mem_inter,mem_union]
    grind
  have hf : (E ∩ B) ∩ (F ∩ A) = E ∩ F := by
    ext e
    simp only [mem_inter]
    grind
  rw [he,← hf,card_union_add_card_inter]

theorem forced_joint (hE : E ⊆ A) (hF : F ⊆ B) (t u : ℝ) :
    (∑ e ∈ E ∪ F, jointField A B t u e) =
      ((E.card:ℝ)+F.card)*t + (((E ∩ B).card:ℝ)+(F ∩ A).card-2*(E ∩ F).card)*t -
        (((E ∩ B).card:ℝ)+(F ∩ A).card-(E ∩ F).card)*u := by
  have h (S T U : Finset ι) (hs : S ⊆ U) :
      (((S ∪ T) ∩ U).card:ℝ)+ (S ∩ T).card = S.card + ((T ∩ U).card:ℝ) := by
    have hh : (S ∪ T) ∩ U = S ∪ (T ∩ U) := by
      ext e
      simp only [mem_inter,mem_union]
      grind
    have hl : S ∩ (T ∩ U) = S ∩ T := by
      ext e
      simp only [mem_inter]
      grind
    rw [hh,← hl,← Nat.cast_add,card_union_add_card_inter,Nat.cast_add]
  have ha := h E F A hE
  have hb := h F E B hF
  rw [union_comm F,inter_comm F E] at hb
  have hc : (((E ∪ F) ∩ A ∩ B).card:ℝ) + (E ∩ F).card =
      ((E ∩ B).card:ℝ) + (F ∩ A).card := by exact_mod_cast overlap_union hE hF
  unfold jointField
  rw [sum_sub_distrib,sum_add_distrib,sum_patch,sum_patch,sum_patch,← inter_assoc]
  linarith only [congrArg (· * t) ha,congrArg (· * t) hb,congrArg (· * u) hc]

end Edge
end Response.Zigzag.Replica.FibreRepair
