module

public import ZigzagShadowProject
@[expose] public section

open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.Shadow
open Residue FibreRepair
variable {n x : ℕ} {V : Block n}

abbrev Outside (V : Block n) := ↥(ER.pairs n \ inside V).powerset

def outside (V : Block n) (X : Graph n) : Outside V :=
  ⟨X.val \ inside V,mem_powerset.mpr (sdiff_subset_sdiff (mem_powerset.mp X.property) (Subset.refl _))⟩

theorem split_bijective (h : V.card = x) :
    Function.Bijective (fun X : Graph n => (project h X, outside V X)) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,?_⟩
  · intro X Y he
    have hi : project h X = project h Y := congrArg Prod.fst he
    have ho : outside V X = outside V Y := congrArg Prod.snd he
    apply Subtype.ext
    ext e
    by_cases ha : e ∈ inside V
    · rw [← edge_image h] at ha
      obtain ⟨f,_,rfl⟩ := mem_map.mp ha
      rw [← mem_project,← mem_project,hi]
    have hh : e ∈ (outside V X).val ↔ e ∈ (outside V Y).val := by rw [ho]
    simpa only [outside,mem_sdiff,ha,not_false_eq_true,and_true] using hh
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_coe,Fintype.card_coe,
    card_powerset,card_powerset,card_powerset,← pow_add]
  have hc : (ER.pairs x).card = (inside V).card := by rw [← edge_image h,card_map]
  rw [hc,add_comm,card_sdiff_add_card_eq_card (inside_subset V)]

theorem project_product (h : V.card = x) (f : Graph x → ℝ) (g : Outside V → ℝ) :
    finiteMean (fun X : Graph n => f (project h X) * g (outside V X)) = finiteMean f * finiteMean g := by
  let e := Equiv.ofBijective _ (split_bijective h)
  have ht := Fintype.sum_equiv e (fun X => f (project h X) * g (outside V X))
    (fun P => f P.1 * g P.2) (fun _ => rfl)
  rw [Fintype.sum_prod_type] at ht
  unfold finiteMean
  rw [ht,Fintype.card_congr e,Fintype.card_prod,Nat.cast_mul,div_mul_div_comm]
  simp only [← mul_sum,← sum_mul]

theorem project_mean (h : V.card = x) (f : Graph x → ℝ) :
    finiteMean (fun X : Graph n => f (project h X)) = finiteMean f := by
  have ht := project_product h f (fun _ => 1)
  have ho : (0:ℝ) < Fintype.card (Outside V) := by
    rw [Fintype.card_coe,card_powerset]; positivity
  simpa only [finiteMean,mul_one,sum_const,card_univ,nsmul_eq_mul,div_self ho.ne'] using ht

#print axioms project_mean
#print axioms project_product
end Response.Zigzag.Replica.Shadow
