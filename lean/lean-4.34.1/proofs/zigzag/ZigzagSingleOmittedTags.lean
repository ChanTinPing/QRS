module

public import ZigzagTwoContactGroups
public import ZigzagTaggedEnvelopeRestoration
@[expose] public section

/-! Actual omitted private tags of a single proper placement have
two contacts and contain no full-cap traced group. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue

theorem single_groupContacts {n : ℕ} (P : Finset (Block n))
    (dis : (P : Set (Block n)).PairwiseDisjoint id) (U : Block n) :
    groupContacts P U = (inside U ∩ internal P).card := by
  have e : inside U ∩ internal P = P.biUnion (fun D => inside (D ∩ U)) := by
    unfold internal
    rw [inter_biUnion]
    congr 1
    funext D
    rw [inside_inter,inter_comm]
  rw [e,card_biUnion]
  · unfold groupContacts
    simp_rw [inside_size]
  · intro D hD E hE neq
    apply disjoint_left.mpr
    intro v hv he
    have hd := (mem_inter.mp (mem_product.mp (mem_filter.mp hv).1).1).1
    have he' := (mem_inter.mp (mem_product.mp (mem_filter.mp he).1).1).1
    exact disjoint_left.mp (dis hD hE neq) hd he'

set_option maxHeartbeats 1100000 in
theorem single_omittedTags_le {n b : ℕ} {η zmax chargeScale : ℝ} (hb : 3 ≤ b) (hbn : b < n)
    (P : Finset (Block n)) (dis : (P : Set (Block n)).PairwiseDisjoint id)
    (cap : ∀ D ∈ P, D.card ≤ b) (θ : EdgeField n) (γ : Label n b → ℝ)
    (chargeScale1 : 1 ≤ chargeScale) (ηn : 0 ≤ η) (ηs : η*(b.choose 2) ≤ 1)
    (field : ∀ e ∈ ER.pairs n, |θ e| ≤ η) (tag : ∀ s, 0 ≤ γ s ∧ 1-exp (-γ s) ≤ zmax)
    (zn : 0 ≤ zmax) : omittedTagIntensity (internal P) θ γ ≤
      exp 1*zmax*expected n b *
        (exp (chargeScale*placementTerm n b b 2+chargeScale^2*(∑ j ∈ Ico 3 b, placementTerm n b b j))/chargeScale^2) := by
  let B := omittedTags (internal P) b
  let Ω := B.image Subtype.val
  let V := (univ : Block n)
  have vn : V.card = n := by simp [V]
  have total : ∑ D ∈ P, D.card ≤ V.card := by
    change (∑ D ∈ P, (id D).card) ≤ V.card
    rw [← card_biUnion dis]
    exact card_le_card (subset_univ _)
  have sub : Ω ⊆ V.powersetCard b := by
    intro U u
    obtain ⟨s,_,rfl⟩ := mem_image.mp u
    exact s.property
  have test (s : Label n b) (hs : s ∈ B) : ¬ inside s.val ⊆ internal P ∧ 2 ≤ groupContacts P s.val := by
    obtain ⟨left,ret⟩ := mem_sdiff.mp hs
    have le : ¬ retained (internal P) s := by
      intro r
      exact ret (mem_filter.mpr ⟨mem_univ _,r⟩)
    rw [single_groupContacts P dis]
    refine ⟨fun h => (mem_sdiff.mp left).2 (mem_filter.mpr ⟨mem_univ _,h⟩),?_⟩
    unfold retained at le
    omega
  have proper (U : Block n) (u : U ∈ Ω) (D : Block n) (d : D ∈ P) : (D ∩ U).card < b := by
    obtain ⟨s,hs,rfl⟩ := mem_image.mp u
    by_contra! large
    have e : D ∩ s.val = s.val := eq_of_subset_of_card_le inter_subset_right (by
      rw [(mem_powersetCard.mp s.property).2]; exact large)
    have h : s.val ⊆ D := e ▸ inter_subset_left
    apply (test s hs).1
    intro v hv
    refine mem_biUnion.mpr ⟨D,d,?_⟩
    obtain ⟨⟨ha,hb⟩,lt⟩ := mem_filter.mp hv |>.imp_left mem_product.mp
    exact mem_filter.mpr ⟨mem_product.mpr ⟨h ha,h hb⟩,lt⟩
  have hs (U : Block n) (u : U ∈ Ω) : 2 ≤ groupContacts P U := by
    obtain ⟨s,hs,rfl⟩ := mem_image.mp u
    exact (test s hs).2
  have core := twoContactGroup_average V P Ω (by rwa [vn]) hb sub cap total dis proper hs chargeScale1
  rw [vn] at core
  let c := exp 1*zmax/(2:ℝ)^(b.choose 2)
  have point (s : Label n b) (_ : s ∈ B) :
      taggedMarginal (internal P) θ (fun s => 1-exp (-γ s)) s ≤ c*(2:ℝ)^groupContacts P s.val := by
    have h := tiltedAbsence_le (internal P) (inside s.val) θ ηn (inside_subset _)
      (fun e he => field e (inside_subset _ he))
    rw [inside_size,(mem_powersetCard.mp s.property).2,← single_groupContacts P dis] at h
    have nn : 0 ≤ 1-exp (-γ s) := sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (tag s).1))
    unfold taggedMarginal c
    refine (mul_le_mul_of_nonneg_left h nn).trans ?_
    let w := (2:ℝ)^groupContacts P s.val
    let Q := (2:ℝ)^(b.choose 2)
    change (1-exp (-γ s))*(exp (η*(b.choose 2))*w/Q) ≤ exp 1*zmax/Q*w
    rw [← mul_div_assoc,div_mul_eq_mul_div,← mul_assoc]
    apply div_le_div_of_nonneg_right _ (show 0 ≤ Q by unfold Q; positivity)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul (tag s).2 (exp_le_exp.mpr ηs) (exp_pos _).le zn)
      (show 0 ≤ w by unfold w; positivity)).trans_eq (by ring)
  have e : (∑ s ∈ B, (2:ℝ)^groupContacts P s.val) = ∑ U ∈ Ω, (2:ℝ)^groupContacts P U := by
    unfold Ω
    rw [sum_image]
    exact fun _ _ _ _ e => Subtype.ext e
  have choose_pos : 0 < (n.choose b:ℝ) := by exact_mod_cast Nat.choose_pos hbn.le
  unfold omittedTagIntensity
  refine (sum_le_sum point).trans ?_
  rw [← mul_sum,e]
  have useful := mul_le_mul_of_nonneg_left ((div_le_iff₀ choose_pos).mp core) (show 0 ≤ c by unfold c; positivity)
  refine useful.trans_eq ?_
  unfold c expected
  ring

end Response.Zigzag.Replica.FibreRepair
