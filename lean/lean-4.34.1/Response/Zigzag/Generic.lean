module

public import Response.Zigzag.Dirt
public import Response.Zigzag.Discrepancy
@[expose] public section

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Hazard
open Residue
variable {n b q k : ℕ} {S V : Block n} {P : Finset (Block n)}
  {e f : Fin n × Fin n} {E F : ER.Edges n}

def ends (e : Fin n × Fin n) : Block n := {e.1,e.2}

theorem end_size (he : e ∈ ER.pairs n) : (ends e).card = 2 := by
  simp [ends,(mem_filter.mp he).2.ne]

theorem end_inside (he : e ∈ ER.pairs n) : e ∈ inside (ends e) := by
  simp [inside,ends,(mem_filter.mp he).2]

theorem end_sub (he : e ∈ inside S) : ends e ⊆ S := by
  obtain ⟨h,h'⟩ := mem_product.mp (mem_filter.mp he).1
  simp [ends,h,h',insert_subset_iff]

theorem triple (he : e ∈ ER.pairs n) (hf : f ∈ ER.pairs n) (hne : e ≠ f) :
    3 ≤ (ends e ∪ ends f).card := by
  by_contra! h
  have ha := end_size he
  have hb := end_size hf
  have hc := eq_of_subset_of_card_le (show ends e ⊆ ends e ∪ ends f from subset_union_left) (by omega)
  have hd := eq_of_subset_of_card_le (show ends f ⊆ ends e ∪ ends f from subset_union_right) (by omega)
  have hh : (inside (ends e)).card = 1 := by rw [inside_size,ha];decide
  obtain ⟨x,hx⟩ := card_eq_one.mp hh
  have h₁ := end_inside he
  have h₂ := end_inside hf
  rw [hx,mem_singleton] at h₁
  rw [hd.trans hc.symm,hx,mem_singleton] at h₂
  exact hne (h₁.trans h₂.symm)

def fixed (b : ℕ) (S : Block n) :=
  ((univ.filter (fun t : Label n b => S ⊆ t.val)).card:ℝ)/(2:ℝ)^(b.choose 2)

theorem fixed_exact (hs : S.card ≤ b) (hb : b ≤ n) :
    fixed b S = expected n b * b.choose S.card / n.choose S.card := by
  have hh : (univ.filter (fun t : Label n b => S ⊆ t.val)).card =
      (Cover.labels (powersetCard b (univ : Block n)) S).card := by
    apply card_bij (fun i _ => i.val)
    · exact fun i hi => mem_filter.mpr ⟨i.property,(mem_filter.mp hi).2⟩
    · exact fun i _ j _ h => Subtype.ext h
    intro U hu
    exact ⟨⟨U,(mem_filter.mp hu).1⟩,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hu).2⟩,rfl⟩
  have he := Cover.slice S hs 1
  rw [Cover.intensity,sum_congr rfl (show ∀ U ∈ Cover.labels (powersetCard b (univ : Block n)) S,
      Cover.pay 1 U = 1/(2:ℝ)^(b.choose 2) from fun U hu => by
        rw [Cover.pay,(mem_powersetCard.mp (mem_filter.mp hu).1).2]),
    sum_const,nsmul_eq_mul,one_mul] at he
  have hp := Nat.choose_pos (hs.trans hb)
  rw [fixed,hh,eq_div_iff (by positivity)]
  simpa only [div_eq_mul_inv,one_mul,mul_comm,mul_left_comm,mul_assoc] using he

theorem fixed_bound (hs : q ≤ S.card) (hb : q ≤ b) (hn : b ≤ n) :
    fixed b S ≤ expected n b * ((b:ℝ)/n)^q := by
  obtain ⟨T,ht,hc⟩ := exists_subset_card_eq hs
  have hh : fixed b S ≤ fixed b T := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Nat.cast_le.mpr
    exact card_le_card (fun i hi => mem_filter.mpr ⟨mem_univ _,ht.trans (mem_filter.mp hi).2⟩)
  refine hh.trans ?_
  rw [fixed_exact (hc.trans_le hb) hn,hc,mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by unfold expected; positivity)
  have hp := Nat.choose_pos (hb.trans hn)
  have h' := choose_ratio n b q hn
  by_cases hn' : 0 < n
  · rw [div_pow,div_le_div_iff₀ (by positivity) (by positivity)]
    rw [mul_comm]
    exact_mod_cast h'
  by_cases hq : q = 0
  · simp [hq]
  omega
end Hazard

namespace Hazard
open Residue
variable {n b q k : ℕ} {S V : Block n} {P : Finset (Block n)}
  {e f : Fin n × Fin n} {E F : ER.Edges n}

theorem internal_pairs (P : Finset (Block n)) : internal P ⊆ ER.pairs n := by
  intro e he
  obtain ⟨D,_,he⟩ := mem_biUnion.mp he
  exact inside_subset _ he

theorem internal_bound (hp : P ∈ parts V b k) (hk : k ≤ n) : (internal P).card ≤ n*b^2 := by
  rw [internal_card hp]
  refine le_trans (sum_le_sum (g := fun _ => b^2) ?_) ?_
  · intro D hd
    have hh := (mem_Ico.mp (mem_filter.mp (mem_powerset.mp (mem_filter.mp hp).1 hd)).2).2
    exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left hh.le _)
  rw [sum_const,smul_eq_mul,(mem_filter.mp hp).2.1]
  exact Nat.mul_le_mul_right _ hk

theorem incident_bound (hp : P ∈ parts V b k) (hf : F ⊆ internal P) (x : Fin n) :
    (F.filter fun f => x ∈ ends f).card ≤ b^2 := by
  let L := F.filter fun f => x ∈ ends f
  by_cases hh : L.Nonempty
  · obtain ⟨f,h⟩ := hh
    obtain ⟨D,hd,he⟩ := mem_biUnion.mp (hf (mem_filter.mp h).1)
    have hu : L ⊆ inside D := by
      intro g hg
      obtain ⟨T,ht,hg'⟩ := mem_biUnion.mp (hf (mem_filter.mp hg).1)
      have hh : D = T := by
        by_contra hn
        exact disjoint_left.mp ((mem_filter.mp hp).2.2.2 D hd T ht hn)
          (end_sub he (mem_filter.mp h).2) (end_sub hg' (mem_filter.mp hg).2)
      exact hh.symm ▸ hg'
    refine le_trans (card_le_card hu) ?_
    have hb := (mem_Ico.mp (mem_filter.mp (mem_powerset.mp (mem_filter.mp hp).1 hd)).2).2
    rw [inside_size]
    exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left hb.le _)
  change L.card ≤ _
  rw [not_nonempty_iff_eq_empty.mp hh,card_empty]
  exact Nat.zero_le _

theorem touching_bound (hp : P ∈ parts V b k) (hf : F ⊆ internal P) (e : Fin n × Fin n) :
    (F.filter fun f => ¬ Disjoint (ends e) (ends f)).card ≤ 2*b^2 := by
  let L (x : Fin n) := F.filter fun f => x ∈ ends f
  rw [two_mul]
  refine le_trans (card_le_card ?_) ((card_union_le (L e.1) (L e.2)).trans
    (Nat.add_le_add (incident_bound hp hf _) (incident_bound hp hf _)))
  intro f h
  obtain ⟨hf,hh⟩ := mem_filter.mp h
  obtain ⟨x,hx,hx'⟩ := not_disjoint_iff.mp hh
  simp only [ends,mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl
  · exact mem_union_left _ (mem_filter.mpr ⟨hf,hx'⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨hf,hx'⟩)
end Hazard

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Hazard
open Residue
variable {n b q k : ℕ} {S V : Block n} {P : Finset (Block n)}
  {e f : Fin n × Fin n} {E F : ER.Edges n}

def risk (n b : ℕ) :=
  (n:ℝ)*b^2 * (expected n b * ((b:ℝ)/n)^4) +
  2*(b:ℝ)^2 * (expected n b * ((b:ℝ)/n)^3)

theorem risk_nn (n b : ℕ) : 0 ≤ risk n b := by unfold risk expected; positivity

theorem collision (hp : P ∈ parts V b k) (hf : F ⊆ internal P)
    (hk : k ≤ n) (hb : 4 ≤ b) (hn : b ≤ n) (he : e ∈ ER.pairs n) :
    ∑ f ∈ F.erase e, fixed b (ends e ∪ ends f) ≤ risk n b := by
  let L := F.erase e
  have hh (f) (hf' : f ∈ L) : f ∈ ER.pairs n := internal_pairs _ (hf (mem_erase.mp hf').2)
  rw [← sum_filter_add_sum_filter_not L (fun f => Disjoint (ends e) (ends f))]
  unfold risk
  apply add_le_add
  · have hc : (L.filter fun f => Disjoint (ends e) (ends f)).card ≤ n*b^2 :=
      (card_le_card ((filter_subset _ _).trans ((erase_subset _ _).trans hf))).trans
        (internal_bound hp hk)
    have ht (f) (h : f ∈ L.filter fun f => Disjoint (ends e) (ends f)) :
        4 ≤ (ends e ∪ ends f).card := by
      rw [card_union_of_disjoint (mem_filter.mp h).2,end_size he,end_size (hh f (mem_filter.mp h).1)]
    refine le_trans (sum_le_sum (fun f h => fixed_bound (ht f h) hb hn)) ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by unfold expected; positivity)
  have hc := touching_bound hp ((erase_subset e F).trans hf) e
  refine le_trans (sum_le_sum (fun f h => fixed_bound
    (triple he (hh f (mem_filter.mp h).1) (mem_erase.mp (mem_filter.mp h).1).1.symm)
    (by omega : 3 ≤ b) hn)) ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by unfold expected; positivity)
end Hazard

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Hazard
open Residue
variable {n b q k : ℕ} {S V : Block n} {P : Finset (Block n)}
  {e f : Fin n × Fin n} {E F : ER.Edges n} {Y : Finset (Label n b)}

def countPair (s : Label n b) (F : ER.Edges n) : ℝ := (inside s.val ∩ F).card

theorem total_count (hb : 2 ≤ b) (hn : b ≤ n) (hf : F ⊆ ER.pairs n) :
    (∑ s : Label n b, countPair s F) / (2:ℝ)^(b.choose 2) =
      F.card * Uniform.intensity n b := by
  have he (s : Label n b) :
      countPair s F = ∑ e ∈ F, if e ∈ inside s.val then (1:ℝ) else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,sum_const,nsmul_eq_mul,mul_one,inter_comm]
    rfl
  simp_rw [he]
  rw [sum_comm,sum_div]
  have hi (e) (he : e ∈ F) :
      (∑ s : Label n b, if e ∈ inside s.val then (1:ℝ) else 0) / 2^(b.choose 2) =
        Uniform.intensity n b := by
    have hh (s : Label n b) : e ∈ inside s.val ↔ ends e ⊆ s.val :=
      ⟨end_sub,fun h => Cover.mono_inside h (end_inside (hf he))⟩
    simp_rw [hh]
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    have hc := end_size (hf he)
    rw [← fixed,fixed_exact (hc.trans_le hb) hn,hc]
    rfl
  rw [sum_congr rfl hi,sum_const,nsmul_eq_mul]

theorem second (hd : Disjoint F (Zigzag.holes Y)) {s : Label n b} (hs : s ∉ generic Y F)
    (hf : f ∈ inside s.val ∩ F) :
    ∃ e ∈ F ∪ Zigzag.holes Y, e ≠ f ∧ e ∈ inside s.val := by
  by_contra! h
  apply hs
  refine mem_filter.mpr ⟨mem_univ _,disjoint_left.mpr ?_,card_eq_one.mpr ⟨f,?_⟩⟩
  · intro e he he'
    exact h e (mem_union_right _ he') (fun hh =>
      disjoint_left.mp hd (mem_inter.mp hf).2 (hh ▸ he')) he
  ext e
  rw [mem_singleton]
  constructor
  · intro he
    by_contra hn
    exact h e (mem_union_left _ (mem_inter.mp he).2) hn (mem_inter.mp he).1
  rintro rfl
  exact hf

def cross (Y : Finset (Label n b)) (F : ER.Edges n) (s : Label n b) :=
  ∑ e ∈ F ∪ Zigzag.holes Y, ∑ f ∈ F.erase e,
    if ends e ∪ ends f ⊆ s.val then (1:ℝ) else 0

theorem separate (hd : Disjoint F (Zigzag.holes Y)) (s : Label n b) :
    countPair s F ≤ (if s ∈ generic Y F then 1 else 0) + cross Y F s := by
  by_cases hs : s ∈ generic Y F
  · rw [ite_eq_left hs,countPair,(mem_filter.mp hs).2.2,Nat.cast_one]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> norm_num)
  rw [ite_eq_right hs,zero_add,cross,countPair]
  have hm (e) : ∑ f ∈ F.erase e, (if ends e ∪ ends f ⊆ s.val then (1:ℝ) else 0) =
      ∑ f ∈ F, if f ≠ e ∧ ends e ∪ ends f ⊆ s.val then (1:ℝ) else 0 := by
    rw [← sum_filter,← sum_filter]
    congr 1
    ext f
    simp [and_assoc,and_left_comm]
  simp_rw [hm]
  rw [sum_comm,← mul_one ((inside s.val ∩ F).card:ℝ),← nsmul_eq_mul,← sum_const]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (show inside s.val ∩ F ⊆ F from inter_subset_right)
    (fun _ _ _ => sum_nonneg fun _ _ => by split <;> norm_num))
  apply sum_le_sum
  intro f hf
  obtain ⟨e,he,hne,he'⟩ := second hd hs hf
  refine le_trans ?_ (single_le_sum (fun _ _ => by split <;> norm_num) he)
  rw [ite_eq_left (And.intro hne.symm (union_subset (end_sub he') (end_sub (mem_inter.mp hf).1)))]
end Hazard

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Hazard
open Residue
variable {n b q k : ℕ} {S V : Block n} {P : Finset (Block n)}
  {e f : Fin n × Fin n} {E F : ER.Edges n} {Y : Finset (Label n b)}

theorem budget_bounds (hp : P ∈ parts V b k) (hf : F ⊆ internal P)
    (hk : k ≤ n) (hb : 4 ≤ b) (hn : b ≤ n) (hd : Disjoint F (Zigzag.holes Y)) :
    budget Y F ≤ F.card * Uniform.intensity n b ∧
    F.card * Uniform.intensity n b ≤ budget Y F + (F ∪ Zigzag.holes Y).card * risk n b := by
  have hh := hf.trans (internal_pairs P)
  rw [← total_count (by omega : 2 ≤ b) hn hh]
  have hg : ((generic Y F).card:ℝ) = ∑ s : Label n b, if s ∈ generic Y F then (1:ℝ) else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    congr 2
    ext s
    simp only [mem_filter,mem_univ,true_and]
  unfold budget
  rw [hg]
  constructor
  · apply div_le_div_of_nonneg_right _ (by positivity)
    apply sum_le_sum
    intro s _
    unfold countPair
    split
    · rename_i h
      rw [(mem_filter.mp h).2.2,Nat.cast_one]
    positivity
  have hx := sum_le_sum (s := univ) (fun s _ => separate hd s)
  rw [sum_add_distrib] at hx
  refine le_trans (div_le_div_of_nonneg_right hx (by positivity)) ?_
  rw [add_div]
  refine add_le_add le_rfl ?_
  unfold cross
  rw [sum_comm,sum_div,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro e he
  rw [sum_comm,sum_div]
  refine le_trans ?_ (collision hp hf hk hb hn ((union_subset hh (holes_pairs Y)) he))
  apply sum_le_sum
  intro f _
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact le_rfl
end Hazard
#print axioms Hazard.budget_bounds

namespace Hazard
open Residue
variable {n b q k : ℕ} {S V : Block n} {P : Finset (Block n)}
  {e f : Fin n × Fin n} {E F : ER.Edges n} {Y : Finset (Label n b)} {w d : ℝ}

def coef (n b : ℕ) := expected n b * ((b:ℝ)/n)^2

theorem kappa_upper (hn : b ≤ n) (hb : 2 ≤ b) : Uniform.intensity n b ≤ coef n b := by
  have hc : 2 ≤ n := hb.trans hn
  have hp := Nat.choose_pos hc
  have hn' : 0 < n := by omega
  unfold Uniform.intensity coef
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by unfold expected; positivity)
  rw [div_pow,div_le_div_iff₀ (by positivity) (by positivity),mul_comm]
  exact_mod_cast choose_ratio n b 2 hn

def toll (n b : ℕ) (w d : ℝ) :=
  ((n:ℝ)*b^2+w*b^2)*risk n b +
    4*((n:ℝ)*b^2*coef n b+d)*Cover.subtotal n b 2 0

theorem upper (g : Cover.Good n b) (he : expected n (b+1) ≤ expected n b)
    (hp : P ∈ parts V b k) (hf : F ⊆ internal P)
    (hk : k ≤ n) (hb : 4 ≤ b) (hd : Disjoint F (Zigzag.holes Y))
    (hw : Y.card ≤ w) (hc : dirt Y ≤ d) :
    ∑ s ∈ generic Y F, debit Y s ≤ -F.card * Uniform.intensity n b + toll n b w d := by
  have hh := budget_bounds hp hf hk hb g.size.le hd
  have h₁ : (F.card:ℝ) ≤ (n:ℝ)*b^2 := by
    exact_mod_cast (card_le_card hf).trans (internal_bound hp hk)
  have h₂ : ((Zigzag.holes Y).card:ℝ) ≤ w*b^2 := by
    have hu : (Zigzag.holes Y).card ≤ Y.card * b^2 := by
      refine le_trans card_biUnion_le ?_
      rw [← smul_eq_mul,← sum_const]
      apply sum_le_sum
      intro i _
      rw [inside_size,(mem_powersetCard.mp i.property).2]
      exact Nat.choose_le_pow _ _
    exact le_trans (by exact_mod_cast hu) (mul_le_mul_of_nonneg_right hw (by positivity))
  have h₃ : ((F ∪ Zigzag.holes Y).card:ℝ) ≤ (n:ℝ)*b^2+w*b^2 :=
    le_trans (by exact_mod_cast card_union_le F (Zigzag.holes Y)) (add_le_add h₁ h₂)
  have h₄ := hh.1.trans (mul_le_mul h₁ (kappa_upper g.size.le (by omega))
    (by unfold Uniform.intensity expected; positivity) (by positivity))
  have hn : 0 ≤ Cover.subtotal n b 2 0 := by
    have := Cover.prem_nn b
    have := Cover.bill_nn n b 2 1 0
    unfold Cover.subtotal
    positivity
  refine le_trans (debit_bound g he Y F) ?_
  unfold toll
  linarith [hh.2,mul_le_mul_of_nonneg_right h₃ (risk_nn n b),
    mul_le_mul_of_nonneg_right (add_le_add h₄ hc) hn]
end Hazard
#print axioms Hazard.upper

end Response.Zigzag.Replica
end
