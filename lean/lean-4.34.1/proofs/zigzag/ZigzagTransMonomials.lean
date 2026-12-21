module

public import ZigzagTransTelescope
public import ZigzagTransField
public import Response.Zigzag.Generic
@[expose] public section

/-! Uniform single- and two-label estimates under nonnegative edge
fields. A clean label pays only the usual ambient pair-overlap mass,
even against a dirty conditioning event. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition
open Residue
variable {n b k : ℕ} {Y : Finset (Label n b)} {E F : ER.Edges n}
  {X : Graph n} {w : Graph n → ℝ}


open Hazard

def fair (b : ℕ) := 1/(2:ℝ)^(b.choose 2)

theorem fair_pos (b : ℕ) : 0 < fair b := by unfold fair; positivity

theorem monomial {t : EdgeField n} {r : ℝ} (nn : ∀ e, 0 ≤ t e) (lim : ∀ e, t e ≤ r)
    (sub : E ⊆ ER.pairs n) :
    (1-E.card*r)/(2:ℝ)^E.card ≤ oddsProbability (ER.pairs n) (odds t) (fun S => E ⊆ S) ∧
    oddsProbability (ER.pairs n) (odds t) (fun S => E ⊆ S) ≤ 1/(2:ℝ)^E.card := by
  rw [oddsProbability_monomial _ _ (odds t) sub (fun _ => (exp_pos _).le)]
  have hp (e) : 0 < odds t e := exp_pos _
  have hq (e) : odds t e ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (nn _))
  constructor
  · calc
      _ ≤ exp (E.card * (-r)) / (2:ℝ)^E.card := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        linarith only [add_one_le_exp (E.card * (-r))]
      _ = ∏ _e ∈ E, exp (-r)/2 := by rw [prod_const,div_pow,Real.exp_natCast_mul]
      _ ≤ _ := prod_le_prod₀ (fun _ _ => by positivity) fun e _ => by
        have h := exp_le_exp.mpr (neg_le_neg (lim e))
        exact (div_le_div_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 2)).trans
          (div_le_div_of_nonneg_left (hp e).le (by linarith [hp e]) (by linarith [hq e]))
  calc
    _ ≤ ∏ _e ∈ E, (1:ℝ)/2 := by
      apply prod_le_prod₀
      · exact fun e _ => div_nonneg (hp e).le (by linarith [hp e])
      intro e _
      rw [div_le_div_iff₀ (by linarith [hp e]) (by norm_num)]
      linarith [hq e]
    _ = _ := by rw [prod_const,div_pow,one_pow]

def nominal (Y : Finset (Label n b)) (s : Label n b) :=
  if Disjoint (inside s.val) (Zigzag.holes Y) then fair b else 0

theorem marginals {t : EdgeField n} {r : ℝ} (nn : ∀ e, 0 ≤ t e) (lim : ∀ e, t e ≤ r)
    {s : Label n b} (hs : s ∈ pending Y) :
    (1-(b.choose 2:ℝ)*r)*nominal Y s ≤
      cubeMarginal (ER.pairs n) (odds t) (req (Zigzag.holes Y)) s ∧
    cubeMarginal (ER.pairs n) (odds t) (req (Zigzag.holes Y)) s ≤ fair b + dirty Y s := by
  have h := monomial nn lim (show req (Zigzag.holes Y) s ⊆ ER.pairs n from
    sdiff_subset.trans (inside_subset _))
  have hy := (mem_sdiff.mp hs).2
  by_cases hd : Disjoint (inside s.val) (Zigzag.holes Y)
  · simp only [req,sdiff_eq_self_of_disjoint hd,inside_size,(mem_powersetCard.mp s.property).2] at h
    simpa only [cubeMarginal,req,sdiff_eq_self_of_disjoint hd,nominal,ite_eq_left hd,
      dirty,hd,or_true,ite_true,add_zero,fair,mul_one_div] using h
  rw [nominal,ite_eq_right hd,mul_zero]
  refine ⟨oddsProbability_nonneg _ _ (fun _ => (exp_pos _).le) _,h.2.trans ?_⟩
  rw [dirty,ite_eq_right (not_or.mpr ⟨hy,hd⟩)]
  exact le_add_of_nonneg_left (fair_pos _).le

theorem mem_links {I X : Type} [DecidableEq X] {J : Finset I} {s : I → Finset X} {i j : I} :
    j ∈ links s J i ↔ j ∈ J ∧ i ≠ j ∧ ¬ Disjoint (s j) (s i) := mem_filter

theorem link_near {J : Finset (Label n b)} {s l : Label n b}
    (hl : l ∈ links (req E) J s) : l ∈ Hazard.near s := by
  obtain ⟨_,hne,h⟩ := mem_links.mp hl
  obtain ⟨e,he,hf⟩ := not_disjoint_iff.mp h
  have hc := card_pos.mpr (show (inside (s.val ∩ l.val)).Nonempty by
    rw [inside_inter]
    exact ⟨e,mem_inter.mpr ⟨(mem_sdiff.mp hf).1,(mem_sdiff.mp he).1⟩⟩)
  rw [inside_size] at hc
  exact mem_filter.mpr ⟨mem_univ _,hne.symm,le_of_not_gt fun h => by
    rw [Nat.choose_eq_zero_of_lt h] at hc; omega⟩

theorem pair_upper {t : EdgeField n} {r : ℝ} (nn : ∀ e, 0 ≤ t e) (lim : ∀ e, t e ≤ r)
    (E : ER.Edges n) (s l : Label n b) :
    cubePairMass (ER.pairs n) (odds t) (req E) s l ≤
      (1/(2:ℝ)^(req E l).card)*((2:ℝ)^((s.val ∩ l.val).card.choose 2) / (2:ℝ)^(req E s).card) := by
  let S := req E s
  let L := req E l
  have su : S ⊆ ER.pairs n := sdiff_subset.trans (inside_subset _)
  have lu : L ⊆ ER.pairs n := sdiff_subset.trans (inside_subset _)
  have h := (monomial nn lim (union_subset su lu)).2
  unfold cubePairMass
  rw [oddsProbability_congr (ER.pairs n) (odds t) (P := fun A => req E s ⊆ A ∧ req E l ⊆ A)
    (Q := fun A => S ∪ L ⊆ A) (fun _ _ => union_subset_iff.symm)]
  refine h.trans ?_
  have hi : (S ∩ L).card ≤ (s.val ∩ l.val).card.choose 2 := by
    rw [← inside_size,inside_inter]
    exact card_le_card (inter_subset_inter sdiff_subset sdiff_subset)
  rw [div_mul_div_comm,one_mul,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
    ← pow_add,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by
    change L.card + S.card ≤ _ + (S ∪ L).card
    have := card_union_add_card_inter S L
    omega)
#print axioms pair_upper

end Response.Zigzag.Replica.FibreRepair.Transition
end
