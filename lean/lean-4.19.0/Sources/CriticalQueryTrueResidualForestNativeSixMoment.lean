module

public import CriticalQueryTrueResidualForestNativeSixGeometry
public import BookPrivateCavitySameMStaticObservedActualRankCarrier
public import Mathlib.Data.Fintype.CardEmbedding
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Filter JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.CodegreeMomentAssembly
open JSP960.RemovalProcess JSP960.TerminalInvariants
open scoped Classical Topology
noncomputable section

def forestSixEmbeddingEquiv (n : ℕ) (c : Fin 6→Fin 6) :
    ForestSixBoundedEmbed n c≃SixPatternEmbed (range n) c where
  toFun f := ⟨fun i=>((f i):ℕ),fun i j h=>f.injective (Fin.ext h),fun i=>mem_range.mpr (f i).isLt⟩
  invFun f := {
    toFun := fun i=>⟨f.val i,mem_range.mp (f.property.2 _)⟩
    inj' := fun i j h=>f.property.1 (congrArg Fin.val h) }
  left_inv f := by ext i; rfl
  right_inv f := by apply Subtype.ext; funext i; rfl

theorem forest_six_template_native_hit (n : ℕ) (c : Fin 6→Fin 6)
    (f : ForestSixBoundedEmbed n c) (hLoop : ∀ i,c i≠c (i+1)) (g : Graph) :
    sixTemplateOK (forestNativeGraph g) c (forestSixEmbeddingEquiv n c f).val ↔
      forestSixSupport f⊆g.toFinset := by
  constructor
  · intro h e he
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    exact List.mem_toFinset.mpr (h i).2
  · intro h i
    exact ⟨fun he=>hLoop i (congrArg Subtype.val (f.injective (Fin.ext he))),
      List.mem_toFinset.mp (h (mem_image.mpr ⟨i,mem_univ _,rfl⟩))⟩

theorem forest_six_native_template_count (n : ℕ) (c : Fin 6→Fin 6)
    (hLoop : ∀ i,c i≠c (i+1)) (g : Graph) :
    (sixTemplateCount (range n) (forestNativeGraph g) c:ℝ)=
      ∑ f : ForestSixBoundedEmbed n c,bit (t4SeedHit (forestSixSupport f) g) := by
  classical
  let H := fun f : ForestSixBoundedEmbed n c=>forestSixSupport f⊆g.toFinset
  let e := forestSixEmbeddingEquiv n c
  have he : {f : ForestSixBoundedEmbed n c // H f} ≃
      {u : SixPatternEmbed (range n) c // sixTemplateOK (forestNativeGraph g) c u.val} := {
    toFun := fun f=>⟨e f.val,(forest_six_template_native_hit n c f.val hLoop g).mpr f.property⟩
    invFun := fun f=>⟨e.symm f.val,(forest_six_template_native_hit n c (e.symm f.val) hLoop g).mp
      (by rw [e.apply_symm_apply]; exact f.property)⟩
    left_inv := fun f=>Subtype.ext (e.symm_apply_apply f.val)
    right_inv := fun f=>Subtype.ext (e.apply_symm_apply f.val)}
  unfold sixTemplateCount
  rw [←Nat.card_congr he,Nat.card_eq_fintype_card,Fintype.card_subtype]
  unfold bit t4SeedHit H
  simp only [card_filter,Nat.cast_sum]
  apply sum_congr rfl
  intro f _
  by_cases hf : forestSixSupport f⊆g.toFinset <;> simp [hf]

theorem forest_native_template_triangle_zero (n : ℕ) (F : Finset Edge) (t : Offer)
    (hT : faceEdges t⊆F) : t4OriginalPositive n F=0 := by
  classical
  unfold t4OriginalPositive prob
  apply sum_eq_zero
  intro r _
  let G := actualRankTerminal (physicalCompleteOffers n) (physicalCompleteGraph n) r
  have hNot : ¬F⊆G.toFinset := by
    intro hf
    have ht := hT.trans hf
    have hTF := terminal_triangleFree (physicalRankTerminal_isTerminal n r)
    apply hTF t.a t.b t.c
    have ha : (t.a,t.b)∈G := List.mem_toFinset.mp (ht (by simp [Offer.edges]))
    have hb : (t.b,t.c)∈G := List.mem_toFinset.mp (ht (by simp [Offer.edges]))
    have hc : (t.a,t.c)∈G := List.mem_toFinset.mp (ht (by simp [Offer.edges]))
    exact ⟨t.ab.ne,t.bc.ne,(t.ab.trans t.bc).ne.symm,Or.inl ha,Or.inl hb,Or.inr hc⟩
  change _ * bit (t4SeedHit F G)=0
  simp [t4SeedHit,bit,hNot]

def forestNativeTemplateMean (n : ℕ) (c : Fin 6→Fin 6) : ℝ :=
  let T := physicalCompleteOffers n
  let G := physicalCompleteGraph n
  let D := actualRankLaw T
  forestExpect D.outcomes D.weight (fun r=>
    (sixTemplateCount (range n) (forestNativeGraph (actualRankTerminal T G r)) c:ℝ))

set_option maxHeartbeats 500000 in
theorem forest_native_template_mean_sum (n : ℕ) (c : Fin 6→Fin 6)
    (hLoop : ∀ i,c i≠c (i+1)) :
    forestNativeTemplateMean n c=
      ∑ f : ForestSixBoundedEmbed n c,t4OriginalPositive n (forestSixSupport f) := by
  classical
  unfold forestNativeTemplateMean
  simp only [forest_six_native_template_count n c hLoop]
  exact first_eq_query_sum (actualRankLaw (physicalCompleteOffers n)) univ
    (fun r f=>t4SeedHit (forestSixSupport f)
      (actualRankTerminal (physicalCompleteOffers n) (physicalCompleteGraph n) r))

theorem forest_native_template_mean_card_cap (n : ℕ) (c : Fin 6→Fin 6)
    (hLoop : ∀ i,c i≠c (i+1)) :
    forestNativeTemplateMean n c≤(n:ℝ)^(sixPatternVertices c).card := by
  rw [forest_native_template_mean_sum n c hLoop]
  have h (f : ForestSixBoundedEmbed n c) : t4OriginalPositive n (forestSixSupport f)≤1 := by
    unfold t4OriginalPositive prob
    rw [←(actualRankLaw (physicalCompleteOffers n)).total]
    apply sum_le_sum
    intro r hr
    unfold bit
    split
    · rw [mul_one]
    · rw [mul_zero]
      exact (actualRankLaw (physicalCompleteOffers n)).weight_nonneg r hr
  refine (sum_le_sum (s:=univ) (fun f _=>h f)).trans ?_
  rw [sum_const,nsmul_eq_mul,card_univ,mul_one]
  have hFn : Fintype.card (ForestSixBoundedEmbed n c)≤Fintype.card (SixPatternVertex c→Fin n) :=
    Fintype.card_le_of_injective (fun f : ForestSixBoundedEmbed n c=>f.toFun)
      (fun _ _ h=>Function.Embedding.ext (congrFun h))
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] at hFn
  exact_mod_cast hFn

end
end JSP960.CriticalQuery.FixedSample

