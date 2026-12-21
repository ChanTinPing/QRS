module

public import ZigzagOddsHarris
@[expose] public section

/-! A finite independent product law on the present coordinates. These
coordinates can include both free edges and private tag bits. The two
splitting identities provide the conditioning steps in ordered avoidance. -/
open Finset
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

variable {X : Type} [DecidableEq X]

def oddsNormaliser (B : Finset X) (odds : X → ℝ) : ℝ := ∏ x ∈ B, (1+odds x)

def oddsProbability (B : Finset X) (odds : X → ℝ) (P : Finset X → Prop) : ℝ :=
  oddsSum B odds (fun S => if P S then 1 else 0)/oddsNormaliser B odds

theorem oddsNormaliser_sum (B : Finset X) (odds : X → ℝ) :
    oddsSum B odds (fun _ => 1)= oddsNormaliser B odds := by
  unfold oddsSum oddsNormaliser
  rw [show (∏ x ∈ B, (1+odds x)) = ∏ x ∈ B, (odds x+1) by simp only [add_comm],prod_add]
  simp

theorem oddsSum_split (B F : Finset X) (odds : X → ℝ) (f g : Finset X → ℝ)
    (hF : F ⊆ B) :
    oddsSum B odds (fun S => f (S∩F)*g (S\F)) = oddsSum F odds f * oddsSum (B\F) odds g := by
  unfold oddsSum
  rw [sum_mul]
  simp only [mul_sum]
  rw [← sum_product (s:=F.powerset) (t:=(B\F).powerset)
    (f:=fun p => (∏ x ∈ p.1, odds x)*f p.1*((∏ x ∈ p.2, odds x)*g p.2))]
  apply sum_bij (fun S _ => (S∩F,S\F))
  · intro S hS
    exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,
      mem_powerset.mpr (sdiff_subset_sdiff_left F (mem_powerset.mp hS))⟩
  · intro S hS T hT eq
    simp only [Prod.mk.injEq] at eq
    rw [← sdiff_union_inter S F,← sdiff_union_inter T F,eq.1,eq.2]
  · rintro ⟨S,T⟩ h
    obtain ⟨hS,hT⟩ := mem_product.mp h
    have hs := mem_powerset.mp hS
    have ht := mem_powerset.mp hT
    have d := disjoint_of_subset_left ht disjoint_sdiff_self_left
    refine ⟨S ∪ T,mem_powerset.mpr (union_subset (hs.trans hF) (ht.trans sdiff_subset)),?_⟩
    simp only [Prod.mk.injEq]
    constructor
    · rw [union_inter_distrib_right,inter_eq_left.mpr hs,disjoint_iff_inter_eq_empty.mp d,union_empty]
    · rw [union_sdiff_distrib,sdiff_eq_empty_iff_subset.mpr hs,sdiff_eq_left.mpr d,empty_union]
  · intro S hS
    simp only
    have eq : (∏ e ∈ S, odds e) = (∏ e ∈ S∩F, odds e)*(∏ e ∈ S\F, odds e) := by
      conv_lhs => rw [← sdiff_union_inter S F,prod_union (disjoint_of_subset_right inter_subset_right disjoint_sdiff_self_left)]
      rw [mul_comm]
    rw [eq]
    ring

theorem oddsProbability_force (B F : Finset X) (odds : X → ℝ) (P : Finset X → Prop)
    (hF : F ⊆ B) (nn : ∀ x, 0 ≤ odds x) :
    oddsProbability B odds (fun S => F ⊆ S ∧ P (S\F)) =
      oddsProbability B odds (fun S => F ⊆ S) * oddsProbability (B\F) odds P := by
  let f (S : Finset X) : ℝ := @ite ℝ (F ⊆ S) (Classical.propDecidable _) 1 0
  let g (S : Finset X) : ℝ := if P S then 1 else 0
  have on (S : Finset X) : F ⊆ S∩F ↔ F ⊆ S := ⟨fun h => h.trans inter_subset_left,
    fun h => subset_inter h Subset.rfl⟩
  have main (S : Finset X) : @ite ℝ (F ⊆ S ∧ P (S\F)) (Classical.propDecidable _) 1 0 = f (S∩F)*g (S\F) := by
    simp only [f,g,on]
    split_ifs <;> simp_all
  have one_support (S : Finset X) : f (S∩F)*(1:ℝ) = f S := by
    by_cases h : F ⊆ S <;> simp [f,on,h]
  have pos : 0 < oddsNormaliser (B\F) odds := by
    unfold oddsNormaliser
    exact prod_pos fun x _ => by linarith [nn x]
  unfold oddsProbability
  change oddsSum B odds _ / _ = oddsSum B odds f / _ * (oddsSum (B\F) odds g / _)
  rw [funext main,oddsSum_split _ _ _ _ _ hF]
  have fs := oddsSum_split B F odds f (fun _ => 1) hF
  simp only [one_support] at fs
  rw [fs,oddsNormaliser_sum]
  have pos' : 0 < oddsNormaliser B odds := by
    unfold oddsNormaliser
    exact prod_pos fun x _ => by linarith [nn x]
  field_simp [pos.ne',pos'.ne']

theorem oddsProbability_monomial (B F : Finset X) (odds : X → ℝ)
    (hF : F ⊆ B) (nn : ∀ x, 0 ≤ odds x) :
    oddsProbability B odds (fun S => F ⊆ S) = ∏ x ∈ F, odds x/(1+odds x) := by
  let f (S : Finset X) : ℝ := @ite ℝ (F ⊆ S) (Classical.propDecidable _) 1 0
  have on (S : Finset X) : F ⊆ S∩F ↔ F ⊆ S := ⟨fun h => h.trans inter_subset_left,
    fun h => subset_inter h Subset.rfl⟩
  have one_support (S : Finset X) : f (S∩F)*(1:ℝ) = f S := by
    by_cases h : F ⊆ S <;> simp [f,on,h]
  have split := oddsSum_split B F odds f (fun _ => 1) hF
  simp only [one_support,oddsNormaliser_sum] at split
  have single : oddsSum F odds f = ∏ x ∈ F, odds x := by
    unfold oddsSum f
    simp only [mul_ite,mul_one,mul_zero]
    rw [← sum_filter,show (F.powerset.filter (fun S => F ⊆ S)) = {F} by
      ext S
      simp only [mem_filter,mem_powerset,mem_singleton]
      exact ⟨fun h => Subset.antisymm h.1 h.2,fun e => e ▸ ⟨Subset.rfl,Subset.rfl⟩⟩,sum_singleton]
  have norm : oddsNormaliser B odds = oddsNormaliser F odds * oddsNormaliser (B\F) odds := by
    unfold oddsNormaliser
    conv_lhs => rw [← sdiff_union_of_subset hF,prod_union disjoint_sdiff_self_left,mul_comm]
  have pos : 0 < oddsNormaliser (B\F) odds := by
    unfold oddsNormaliser
    exact prod_pos fun x _ => by linarith [nn x]
  unfold oddsProbability
  change oddsSum B odds f / oddsNormaliser B odds = _
  rw [split,single,norm,prod_div_distrib]
  change ((∏ x ∈ F, odds x)*oddsNormaliser (B\F) odds) / (oddsNormaliser F odds*oddsNormaliser (B\F) odds) =
    (∏ x ∈ F, odds x)/oddsNormaliser F odds
  exact mul_div_mul_right _ _ pos.ne'

end Response.Zigzag.Replica.FibreRepair
