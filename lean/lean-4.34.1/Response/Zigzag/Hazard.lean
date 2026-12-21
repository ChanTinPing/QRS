module

public import Response.Zigzag.SingleSide
@[expose] public section

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Hazard
open Residue
variable {n b : ℕ} {Y : Finset (Label n b)} {F E : ER.Edges n} {J : Finset (Label n b)}

def keep (Y : Finset (Label n b)) (F : ER.Edges n) (J : Finset (Label n b)) :=
  (fibre Y).filter (fun G => ∀ s ∈ J, ¬Disjoint G.val (inside s.val \ F))

theorem mem {G : Graph n} : G ∈ keep Y F J ↔
    seen G b = Y ∧ ∀ s ∈ J, ¬Disjoint G.val (inside s.val \ F) := by
  simp [keep,fibre]

theorem stable (h : Disjoint E (Zigzag.holes Y)) (G : Graph n)
    (hg : cleared E G ∈ keep Y F J) : G ∈ keep Y F J := by
  obtain ⟨hy,hj⟩ := mem.mp hg
  exact mem.mpr ⟨restore h G hy,fun s hs hh => hj s hs (hh.mono_left sdiff_subset)⟩

theorem clear_sum (Ω : Finset (Graph n)) (he : E ⊆ ER.pairs n) :
    (∑ G : Graph n, if cleared E G ∈ Ω then (1:ℝ) else 0) =
      2^E.card * tally Ω (fun G => Disjoint G.val E) := by
  rw [cleared_sum E he (fun G => if G ∈ Ω then (1:ℝ) else 0)]
  simp only [← sum_filter,sum_const,nsmul_eq_mul,mul_one,tally]
  congr 3
  ext G
  simp only [mem_filter,mem_univ,true_and,and_comm]

theorem absence (Y J : Finset (Label n b)) (F : ER.Edges n)
    (he : E ⊆ ER.pairs n) (hd : Disjoint E (Zigzag.holes Y)) :
    tally (keep Y F J) (fun G => Disjoint G.val E) ≤
      (keep Y F J).card / (2:ℝ)^E.card := by
  rw [le_div_iff₀' (by positivity),← clear_sum _ he]
  have hs : (∑ G : Graph n, if G ∈ keep Y F J then (1:ℝ) else 0) = (keep Y F J).card := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    congr 2
    ext G
    simp only [mem_filter,mem_univ,true_and]
  rw [← hs]
  apply sum_le_sum
  intro G _
  split_ifs with h h' h'
  · exact le_rfl
  · exact (h' (stable hd G h)).elim
  · norm_num
  exact le_rfl

theorem clear_count (Ω : Finset (Graph n)) (he : E ⊆ ER.pairs n) :
    tally Ω (fun G => cleared E G ∈ Ω) ≤
      2^E.card * tally Ω (fun G => Disjoint G.val E) := by
  rw [← clear_sum _ he,← sum_filter,sum_const,nsmul_eq_mul,mul_one,tally,Nat.cast_le]
  apply card_le_card
  intro G hg
  have hh := (@Finset.mem_filter _ (fun G => cleared E G ∈ Ω)
    (fun _ => Classical.propDecidable _) Ω G).mp hg
  exact mem_filter.mpr ⟨mem_univ _,hh.2⟩
end Hazard

namespace Hazard
open Residue
variable {n b : ℕ} {Y : Finset (Label n b)} {F E : ER.Edges n} {J : Finset (Label n b)}

theorem all_le {I : Type} (A : Finset I) (P Q R : I → Prop)
    (h : ∀ i ∈ A, P i ∨ Q i ∨ R i) :
    (A.card:ℝ) ≤ tally A P + tally A Q + tally A R := by
  unfold tally
  rw [← Nat.cast_add,← Nat.cast_add,Nat.cast_le]
  refine le_trans (card_le_card ?_) (le_trans (card_union_le _ _) (Nat.add_le_add_right
    (card_union_le _ _) _))
  intro i hi
  rcases h i hi with hp|hq|hr
  · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hi,hp⟩))
  · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hi,hq⟩))
  exact mem_union_right _ (mem_filter.mpr ⟨hi,hr⟩)

def generic (Y : Finset (Label n b)) (F : ER.Edges n) :=
  univ.filter (fun s : Label n b =>
    Disjoint (inside s.val) (Zigzag.holes Y) ∧ (inside s.val ∩ F).card = 1)

def rest (s : Label n b) (F : ER.Edges n) := inside s.val \ F

def near (s : Label n b) :=
  univ.filter (fun t : Label n b => t ≠ s ∧ 2 ≤ (s.val ∩ t.val).card)

def needs (Y : Finset (Label n b)) (F : ER.Edges n) (J : Finset (Label n b)) (t : Label n b) :=
  (if t ∈ J then rest t F else inside t.val) \ Zigzag.holes Y

theorem ok {G : Graph n} (hg : G ∈ keep Y F J) {t : Label n b} (ht : t ∉ Y) :
    ¬Disjoint G.val (needs Y F J t) := by
  obtain ⟨hy,hj⟩ := mem.mp hg
  have hh : ¬Disjoint G.val (if t ∈ J then rest t F else inside t.val) := by
    split
    · exact hj _ (by assumption)
    exact fun h => ht (hy ▸ mem_filter.mpr ⟨mem_univ _,h⟩)
  obtain ⟨e,he,he'⟩ := not_disjoint_iff.mp hh
  exact not_disjoint_iff.mpr ⟨e,he,Finset.mem_sdiff.mpr ⟨he',
    disjoint_left.mp ((alive Y G).mp hy.ge) he⟩⟩

end Hazard

namespace Hazard
open Residue
variable {n b : ℕ} {Y : Finset (Label n b)} {F E : ER.Edges n} {J : Finset (Label n b)}
  {s t : Label n b} {G : Graph n}

theorem fresh (hs : s ∈ generic Y F) : s ∉ Y := by
  intro h
  obtain ⟨_,hd,hc⟩ := mem_filter.mp hs
  obtain ⟨e,he⟩ := card_pos.mp (by omega : 0 < (inside s.val ∩ F).card)
  exact disjoint_left.mp hd (mem_inter.mp he).1 (mem_biUnion.mpr ⟨s,h,(mem_inter.mp he).1⟩)

theorem disjoint_near (ht : t ≠ s) (h : ¬Disjoint (inside s.val) (inside t.val)) :
    t ∈ near s := by
  have he := not_disjoint_iff.mp h
  obtain ⟨e,he,he'⟩ := he
  have hc : 0 < (inside s.val ∩ inside t.val).card := card_pos.mpr ⟨e,mem_inter.mpr ⟨he,he'⟩⟩
  rw [← inside_inter,inside_size] at hc
  exact mem_filter.mpr ⟨mem_univ _,ht,Nat.le_of_not_gt (fun h => hc.ne' (Nat.choose_eq_zero_of_lt h))⟩

theorem needs_sub (Y J : Finset (Label n b)) (F : ER.Edges n) (t : Label n b) :
    needs Y F J t ⊆ inside t.val := by
  unfold needs rest
  split
  · exact Subset.trans sdiff_subset sdiff_subset
  exact sdiff_subset

theorem hit (hj : J ⊆ generic Y F) (hy : Y ⊆ seen G b)
    (hh : G ∉ keep Y F J) :
    ∃ t ∉ Y, Disjoint G.val (needs Y F J t) := by
  by_contra! h
  have he : seen G b = Y := by
    refine Subset.antisymm ?_ hy
    intro t ht
    by_contra hn
    exact h t hn ((show Disjoint G.val (inside t.val) from (mem_filter.mp ht).2).mono_right
      (needs_sub Y J F t))
  refine hh (mem.mpr ⟨he,?_⟩)
  intro t ht hd
  apply h t (fresh (hj ht))
  rw [needs,ite_eq_left ht]
  exact hd.mono_right sdiff_subset

theorem alternatives (hs : s ∈ generic Y F) (hj : J ⊆ generic Y F) (hn : s ∉ J)
    (hg : G ∈ keep Y F J) :
    Disjoint G.val (inside s.val ∩ F) ∨ cleared (rest s F) G ∈ keep Y F J ∨
    ∃ t ∈ near s, Disjoint G.val (needs Y F J t \ rest s F) := by
  by_cases hd : Disjoint G.val (inside s.val ∩ F)
  · exact Or.inl hd
  by_cases hh : cleared (rest s F) G ∈ keep Y F J
  · exact Or.inr (Or.inl hh)
  have hy : Y ⊆ seen (cleared (rest s F) G) b := (alive _ _).mpr
    (((alive _ _).mp (mem.mp hg).1.ge).mono_left sdiff_subset)
  obtain ⟨t,ht,he⟩ := hit hj hy hh
  have h' : Disjoint G.val (needs Y F J t \ rest s F) := by
    refine disjoint_left.mpr fun e h₁ h₂ =>
      disjoint_left.mp he (mem_sdiff.mpr ⟨h₁,(mem_sdiff.mp h₂).2⟩) (mem_sdiff.mp h₂).1
  have hne : t ≠ s := by
    rintro rfl
    obtain ⟨e,he,he'⟩ := not_disjoint_iff.mp hd
    apply disjoint_left.mp h' he
    rw [needs,ite_eq_right hn]
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(mem_inter.mp he').1,
      disjoint_left.mp (mem_filter.mp hs).2.1 (mem_inter.mp he').1⟩,
      fun h => (mem_sdiff.mp h).2 (mem_inter.mp he').2⟩
  refine Or.inr (Or.inr ⟨t,disjoint_near hne ?_,h'⟩)
  intro h
  apply ok hg ht
  exact disjoint_left.mpr fun e he he' => disjoint_left.mp h' he (mem_sdiff.mpr
    ⟨he',fun hr => disjoint_left.mp h (mem_sdiff.mp hr).1 (needs_sub Y J F t he')⟩)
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
variable {n b : ℕ} {Y : Finset (Label n b)} {F E : ER.Edges n} {J : Finset (Label n b)}
  {s t : Label n b} {G : Graph n}

def free (Y : Finset (Label n b)) (t : Label n b) := inside t.val \ Zigzag.holes Y

def prob (Y : Finset (Label n b)) (t : Label n b) := 1/(2:ℝ)^(free Y t).card

def correction (Y : Finset (Label n b)) (s t : Label n b) :=
  2 * prob Y t * 2^((s.val ∩ t.val).card.choose 2)

theorem loss (hj : J ⊆ generic Y F) (s t : Label n b) :
    tally (keep Y F J) (fun G => Disjoint G.val (needs Y F J t \ rest s F)) ≤
      (keep Y F J).card * correction Y s t := by
  let R := needs Y F J t \ rest s F
  have he : R ⊆ ER.pairs n := sdiff_subset.trans ((needs_sub Y J F t).trans (inside_subset _))
  have hd : Disjoint R (Zigzag.holes Y) := disjoint_left.mpr fun _ h h' =>
    (Finset.mem_sdiff.mp (mem_sdiff.mp h).1).2 h'
  have hc : (free Y t).card ≤ (needs Y F J t).card + 1 := by
    unfold needs free
    split
    · rename_i ht
      have hh : inside t.val \ Zigzag.holes Y ⊆
          (rest t F \ Zigzag.holes Y) ∪ (inside t.val ∩ F) := by
        intro e h
        obtain ⟨he,h'⟩ := mem_sdiff.mp h
        by_cases hx : e ∈ F
        · exact mem_union_right _ (mem_inter.mpr ⟨he,hx⟩)
        exact mem_union_left _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨he,hx⟩,h'⟩)
      exact le_trans (card_le_card hh) ((card_union_le _ _).trans_eq
        (by rw [(mem_filter.mp (hj ht)).2.2]))
    exact Nat.le_succ _
  have hx : (free Y t).card ≤ 1 + (s.val ∩ t.val).card.choose 2 + R.card := by
    have hu := card_sdiff_add_card_inter (needs Y F J t) (rest s F)
    have hv := card_le_card (show needs Y F J t ∩ rest s F ⊆ inside s.val ∩ inside t.val from
      fun _ hh => mem_inter.mpr ⟨(mem_sdiff.mp (mem_inter.mp hh).2).1,
        needs_sub Y J F t (mem_inter.mp hh).1⟩)
    rw [← inside_inter,inside_size] at hv
    unfold R
    omega
  have hh := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hx
  rw [pow_add,pow_add,pow_one] at hh
  refine le_trans (absence Y J F he hd) ?_
  unfold correction prob
  field_simp
  unfold R at hh
  linarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ ((keep Y F J).card:ℝ) by positivity)]
end Hazard

namespace Hazard
open Residue
variable {n b : ℕ} {Y : Finset (Label n b)} {F E : ER.Edges n} {J : Finset (Label n b)}
  {s t : Label n b} {G : Graph n}

def debit (Y : Finset (Label n b)) (s : Label n b) :=
  (2*(∑ t ∈ near s, correction Y s t)-1)/(2:ℝ)^(b.choose 2)

theorem one (hs : s ∈ generic Y F) (hj : J ⊆ generic Y F) (hn : s ∉ J) :
    ((keep Y F (insert s J)).card:ℝ) ≤ (keep Y F J).card * exp (debit Y s) := by
  let Ω := keep Y F J
  let A := rest s F
  let L := ∑ t ∈ near s, correction Y s t
  let q (t : Label n b) (G : Graph n) := Disjoint G.val (needs Y F J t \ A)
  have he : A ⊆ ER.pairs n := sdiff_subset.trans (inside_subset _)
  have hh := all_le Ω (fun G => Disjoint G.val (inside s.val ∩ F))
    (fun G => cleared A G ∈ Ω) (fun G => ∃ t ∈ near s, q t G)
    (fun _ hg => alternatives hs hj hn hg)
  have ha := absence (E := inside s.val ∩ F) Y J F (inter_subset_left.trans (inside_subset s.val))
    ((mem_filter.mp hs).2.1.mono_left inter_subset_left)
  rw [(mem_filter.mp hs).2.2,pow_one] at ha
  have hc := clear_count Ω he
  have hu := unions Ω (near s) q _ (fun t _ => loss hj s t)
  rw [← mul_sum] at hu
  have hx : (Ω.card:ℝ)*(1-2*L) ≤
      2^(b.choose 2)*tally Ω (fun G => Disjoint G.val A) := by
    have hr : A.card+1 = b.choose 2 := by
      have := card_sdiff_add_card_inter (inside s.val) F
      rw [(mem_filter.mp hs).2.2,inside_size,(mem_powersetCard.mp s.property).2] at this
      exact this
    rw [← hr,pow_succ]
    change _ ≤ (Ω.card:ℝ) * L at hu
    linarith
  have ht : ((keep Y F (insert s J)).card:ℝ) + tally Ω (fun G => Disjoint G.val A) =
      Ω.card := by
    have ht : keep Y F (insert s J) =
        @Finset.filter _ (fun G : Graph n => ¬ Disjoint G.val A) (fun _ => Classical.propDecidable _) Ω := by
      ext G
      rw [@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _),mem]
      simp only [Ω,mem,forall_mem_insert,rest,A]
      tauto
    rw [ht,tally,← Nat.cast_add]
    congr 1
    rw [← card_union_of_disjoint]
    · congr 1
      ext G
      simp only [mem_union,@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _)]
      tauto
    apply disjoint_left.mpr
    intro G h h'
    exact ((@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ G).mp h).2
      ((@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ G).mp h').2
  have hh' := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (debit Y s))
    (show (0:ℝ) ≤ Ω.card by positivity)
  refine le_trans ?_ hh'
  change (↑(keep Y F (insert s J)).card:ℝ) ≤ Ω.card*((2*L-1)/(2:ℝ)^(b.choose 2)+1)
  field_simp
  linarith [congrArg (fun z : ℝ => z*2^(b.choose 2)) ht]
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
variable {n b : ℕ} {Y : Finset (Label n b)} {F E : ER.Edges n} {J : Finset (Label n b)}

theorem all_steps (hj : J ⊆ generic Y F) :
    ((keep Y F J).card:ℝ) ≤ (fibre Y).card * exp (∑ s ∈ J, debit Y s) := by
  induction J using Finset.induction_on with
  | empty => simp [keep]
  | @insert s J hn ih =>
    have hh := Subset.trans (subset_insert s _) hj
    rw [sum_insert hn,add_comm,exp_add,← mul_assoc]
    exact (one (hj (mem_insert_self _ _)) hh hn).trans
      (mul_le_mul_of_nonneg_right (ih hh) (exp_pos _).le)

theorem conditional (Y : Finset (Label n b)) (he : E ⊆ ER.pairs n) :
    let F := E \ Zigzag.holes Y
    (((fibre Y).filter fun G => Disjoint G.val E).card:ℝ) ≤
      (fibre Y).card * exp (∑ s ∈ generic Y F, debit Y s) / (2:ℝ)^F.card := by
  intro F
  have hf : F ⊆ ER.pairs n := sdiff_subset.trans he
  have hd : Disjoint F (Zigzag.holes Y) := disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 h'
  let J := generic Y F
  refine le_trans ?_ ((absence Y J F hf hd).trans
    (div_le_div_of_nonneg_right (all_steps (Subset.refl _)) (by positivity)))
  unfold tally
  rw [Nat.cast_le]
  apply card_le_card
  intro G hg
  obtain ⟨hy,hg⟩ := mem_filter.mp hg
  have hd' : Disjoint G.val F := hg.mono_right sdiff_subset
  refine (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ G).mpr ⟨?_,hd'⟩
  refine mem.mpr ⟨(mem_filter.mp hy).2,fun s hs he => ?_⟩
  apply fresh hs
  rw [← (mem_filter.mp hy).2]
  refine mem_filter.mpr ⟨mem_univ _,disjoint_left.mpr fun e he' h' => ?_⟩
  exact disjoint_left.mp he he' (mem_sdiff.mpr ⟨h',disjoint_left.mp hd' he'⟩)
end Hazard
#print axioms Hazard.conditional

end Response.Zigzag.Replica
end
