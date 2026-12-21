module

public import Response.Zigzag.Inversion
@[expose] public section

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Laplace
open Residue
variable {n a b : ℕ} {Y : Finset (Label n a)} {J : Finset (Label n b)}
  {s t : Label n b} {G : Graph n} {E : ER.Edges n} {r : ℝ}

def W (Y : Finset (Label n a)) (r : ℝ) (J : Finset (Label n b)) (G : Graph n) :=
  if seen G a = Y then exp (-r*((seen G b ∩ J).card:ℝ)) else 0

def mass (Y : Finset (Label n a)) (r : ℝ) (J : Finset (Label n b)) :=
  ∑ G : Graph n, W Y r J G

theorem nn (Y : Finset (Label n a)) (r : ℝ) (J : Finset (Label n b)) (G : Graph n) :
    0 ≤ W Y r J G := by unfold W; split <;> positivity

theorem absence (hr : 0 ≤ r) (J : Finset (Label n b))
    (he : E ⊆ ER.pairs n) (hd : Disjoint E (Zigzag.holes Y)) :
    (∑ G : Graph n, if Disjoint G.val E then W Y r J G else 0) ≤
      mass Y r J / (2:ℝ)^E.card := by
  rw [le_div_iff₀' (by positivity),← cleared_sum _ he]
  apply sum_le_sum
  intro G _
  by_cases hh : seen (cleared E G) a = Y
  · rw [W,ite_eq_left hh,W,ite_eq_left (restore hd G hh)]
    apply exp_le_exp.mpr
    apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hr)
    rw [Nat.cast_le]
    apply card_le_card
    intro t ht
    obtain ⟨hg,hj⟩ := mem_inter.mp ht
    have hg' : Disjoint G.val (inside t.val) := (mem_filter.mp hg).2
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hg'.mono_left sdiff_subset⟩,hj⟩
  rw [W,ite_eq_right hh]
  exact nn _ _ _ _

abbrev survives (s : Label n b) (A : ER.Edges n) (G : Graph n) :=
  Disjoint G.val (A \ inside s.val)

theorem loss (hr : 0 ≤ r) (J : Finset (Label n b))
    (s : Label n b) {c : ℕ} (u : Label n c) (he : E ⊆ inside u.val)
    (hd : Disjoint E (Zigzag.holes Y)) :
    (∑ G : Graph n, if survives s E G then W Y r J G else 0) ≤
      mass Y r J * (2^((s.val ∩ u.val).card.choose 2) / 2^E.card) := by
  refine le_trans (absence hr J (sdiff_subset.trans (he.trans (inside_subset _)))
    (hd.mono_left (show E \ inside s.val ⊆ E from sdiff_subset))) ?_
  rw [← mul_one_div]
  refine mul_le_mul_of_nonneg_left ?_ (sum_nonneg fun G _ => nn _ _ _ _)
  have hc : E.card ≤ (s.val ∩ u.val).card.choose 2 + (E \ inside s.val).card := by
    have hu := card_sdiff_add_card_inter E (inside s.val)
    have hv := card_le_card (show E ∩ inside s.val ⊆ inside s.val ∩ inside u.val from
      fun _ hh => mem_inter.mpr ⟨(mem_inter.mp hh).2,he (mem_inter.mp hh).1⟩)
    rw [← inside_inter,inside_size] at hv
    omega
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) hc
end Laplace

namespace Laplace
open Residue
variable {n a b : ℕ} {Y : Finset (Label n a)} {J : Finset (Label n b)}
  {s t : Label n b} {G : Graph n} {E : ER.Edges n} {r : ℝ}

def across (Y : Finset (Label n a)) (s : Label n b) :=
  univ.filter (fun u : Label n a => u ∉ Y ∧ 2 ≤ (s.val ∩ u.val).card)

def cost (Y : Finset (Label n a)) (s : Label n b) (u : Label n a) :=
  (2:ℝ)^((s.val ∩ u.val).card.choose 2) / 2^(Hazard.free Y u).card

theorem common {c : ℕ} (u : Label n c)
    (hd : ¬Disjoint G.val (inside u.val)) (ht : u ∈ seen (cleared (inside s.val) G) c) :
    2 ≤ (s.val ∩ u.val).card ∧ survives s (inside u.val) G := by
  have hh : Disjoint (G.val \ inside s.val) (inside u.val) := (mem_filter.mp ht).2
  obtain ⟨e,he,h'⟩ := not_disjoint_iff.mp hd
  have hx : e ∈ inside s.val := by
    by_contra hn
    exact disjoint_left.mp hh (mem_sdiff.mpr ⟨he,hn⟩) h'
  have hc : 0 < (inside s.val ∩ inside u.val).card := card_pos.mpr ⟨e,mem_inter.mpr ⟨hx,h'⟩⟩
  rw [← inside_inter,inside_size] at hc
  refine ⟨Nat.le_of_not_gt (fun h => hc.ne' (Nat.choose_eq_zero_of_lt h)),?_⟩
  exact disjoint_left.mpr fun _ hg hu => disjoint_left.mp hh
    (mem_sdiff.mpr ⟨hg,(mem_sdiff.mp hu).2⟩) (mem_sdiff.mp hu).1
end Laplace

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Laplace
open Residue
variable {n a b : ℕ} {Y : Finset (Label n a)} {J : Finset (Label n b)}
  {s t : Label n b} {G : Graph n} {E : ER.Edges n} {r : ℝ}

theorem step (hr : 0 ≤ r) (hs : s ∉ J)
    (Y : Finset (Label n a)) (G : Graph n) :
    W Y r J G ≤ W Y r J (cleared (inside s.val) G) +
      (∑ u ∈ across Y s, if survives s (Hazard.free Y u) G then W Y r J G else 0) +
      r*(∑ t ∈ Hazard.near s ∩ J, if survives s (inside t.val) G then W Y r J G else 0) := by
  let G' := cleared (inside s.val) G
  let P (t : Label n b) := survives s (inside t.val) G
  have hn := nn Y r J G
  have ha := nn Y r J G'
  have hu : 0 ≤ ∑ u ∈ across Y s, if survives s (Hazard.free Y u) G then W Y r J G else 0 :=
    sum_nonneg fun _ _ => by split <;> first | assumption | exact le_rfl
  have ht : 0 ≤ ∑ t ∈ Hazard.near s ∩ J, if survives s (inside t.val) G then W Y r J G else 0 :=
    sum_nonneg fun _ _ => by split <;> first | assumption | exact le_rfl
  by_cases hg : seen G a = Y
  · by_cases hg' : seen G' a = Y
    · apply le_trans _ (add_le_add_left (le_add_of_nonneg_right hu) _)
      let D := (Hazard.near s ∩ J).filter P
      have hh : seen G' b ∩ J ⊆ (seen G b ∩ J) ∪ D := by
        intro t h
        obtain ⟨ht',hj⟩ := mem_inter.mp h
        by_cases hx : Disjoint G.val (inside t.val)
        · exact mem_union_left _ (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hx⟩,hj⟩)
        obtain ⟨hl,hd⟩ := common (s := s) t hx ht'
        have hne : t ≠ s := fun h => hs (h ▸ hj)
        exact mem_union_right _ (mem_filter.mpr ⟨mem_inter.mpr
          ⟨mem_filter.mpr ⟨mem_univ _,hne,hl⟩,hj⟩,hd⟩)
      have hd : ((seen G' b ∩ J).card:ℝ) ≤ (seen G b ∩ J).card + (D.card:ℝ) := by
        exact_mod_cast (card_le_card hh).trans (card_union_le _ _)
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      change _ ≤ W Y r J G' + r*((D.card:ℝ)*W Y r J G)
      rw [W,ite_eq_left hg,W,ite_eq_left hg']
      have he := mul_le_mul_of_nonneg_left (add_one_le_exp (-r*D.card))
        (exp_pos (-r*((seen G b ∩ J).card:ℝ))).le
      rw [← exp_add] at he
      have hx := exp_le_exp.mpr (mul_le_mul_of_nonpos_left hd (neg_nonpos.mpr hr))
      rw [mul_add] at hx
      linarith
    have hsub : Y ⊆ seen G' a := (alive _ _).mpr
      (((alive _ _).mp hg.ge).mono_left sdiff_subset)
    obtain ⟨u,hg'',hy⟩ := not_subset.mp (show ¬seen G' a ⊆ Y from
      fun h => hg' (Subset.antisymm h hsub))
    have hx : ¬Disjoint G.val (inside u.val) := fun h => hy (hg ▸ mem_filter.mpr ⟨mem_univ _,h⟩)
    obtain ⟨hl,hd⟩ := common (s := s) u hx hg''
    have hd' : survives s (Hazard.free Y u) G := hd.mono_right
      (fun _ h => Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).1,(Finset.mem_sdiff.mp h).2⟩)
    apply le_add_of_le_of_nonneg _ (mul_nonneg hr ht)
    apply le_add_of_nonneg_of_le ha
    apply le_trans _ (single_le_sum (f := fun t => if survives s (Hazard.free Y t) G then W Y r J G else 0)
      (fun t _ => by split <;> first | assumption | exact le_rfl)
      (show u ∈ across Y s from mem_filter.mpr ⟨mem_univ _,hy,hl⟩))
    rw [ite_eq_left hd']
  have hz : W Y r J G = 0 := by rw [W,ite_eq_right hg]
  nth_rw 1 [hz]
  exact add_nonneg (add_nonneg ha hu) (mul_nonneg hr ht)
end Laplace

namespace Laplace
open Residue
variable {n a b : ℕ} {Y : Finset (Label n a)} {J : Finset (Label n b)}
  {s t : Label n b} {G : Graph n} {E : ER.Edges n} {r : ℝ}

def risk (Y : Finset (Label n a)) (r : ℝ) (s : Label n b) :=
  (∑ u ∈ across Y s, cost Y s u) + r * ∑ t ∈ Hazard.near s, Hazard.plain s t

theorem step_sum (hr : 0 ≤ r) (hs : s ∉ J)
    (hj : ∀ t ∈ J, Disjoint (inside t.val) (Zigzag.holes Y)) :
    mass Y r J ≤ 2^(b.choose 2) *
      (∑ G : Graph n, if Disjoint G.val (inside s.val) then W Y r J G else 0) +
      mass Y r J * risk Y r s := by
  have hh := sum_le_sum (s := univ) (fun G _ => step hr hs Y G)
  rw [sum_add_distrib,sum_add_distrib,cleared_sum _ (inside_subset _),inside_size,
    (mem_powersetCard.mp s.property).2,
    sum_comm (s := univ) (t := across Y s),← mul_sum,
    sum_comm (s := univ) (t := Hazard.near s ∩ J)] at hh
  have hx : (∑ u ∈ across Y s, ∑ G : Graph n, if survives s (Hazard.free Y u) G then W Y r J G else 0)
      ≤ mass Y r J * ∑ u ∈ across Y s, cost Y s u := by
    rw [mul_sum]
    apply sum_le_sum
    intro u _
    exact loss hr J s u sdiff_subset (disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 h')
  have hy : (∑ t ∈ Hazard.near s ∩ J, ∑ G : Graph n, if survives s (inside t.val) G then W Y r J G else 0)
      ≤ mass Y r J * ∑ t ∈ Hazard.near s, Hazard.plain s t := by
    rw [mul_sum]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (show Hazard.near s ∩ J ⊆ Hazard.near s from inter_subset_left) ?_)
    · apply sum_le_sum
      intro t ht
      have hl := loss hr J s t (Subset.refl _) (hj t (mem_inter.mp ht).2)
      rw [inside_size,(mem_powersetCard.mp t.property).2] at hl
      exact hl
    intro t _ _
    exact mul_nonneg (sum_nonneg fun G _ => nn _ _ _ _) (by unfold Hazard.plain; positivity)
  refine hh.trans ?_
  unfold risk
  rw [add_assoc,mul_add,mul_left_comm (mass Y r J) r]
  exact add_le_add le_rfl (add_le_add hx (mul_le_mul_of_nonneg_left hy hr))
end Laplace

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Laplace
open Residue
variable {n a b : ℕ} {Y : Finset (Label n a)} {J : Finset (Label n b)}
  {s t : Label n b} {G : Graph n} {E : ER.Edges n} {r : ℝ}

def debit (Y : Finset (Label n a)) (r : ℝ) (s : Label n b) :=
  (1-exp (-r))*(risk Y r s-1)/2^(b.choose 2)

theorem one (hr : 0 ≤ r) (hs : s ∉ J)
    (hj : ∀ t ∈ J, Disjoint (inside t.val) (Zigzag.holes Y)) :
    mass Y r (insert s J) ≤ mass Y r J * exp (debit Y r s) := by
  have hw (G : Graph n) : W Y r (insert s J) G = W Y r J G -
      (1-exp (-r))*(if Disjoint G.val (inside s.val) then W Y r J G else 0) := by
    unfold W
    by_cases h : seen G a = Y
    · simp only [ite_eq_left h]
      by_cases hg : Disjoint G.val (inside s.val)
      · rw [ite_eq_left hg,inter_insert_of_mem (show s ∈ seen G b from mem_filter.mpr ⟨mem_univ _,hg⟩),
          card_insert_of_notMem (fun h => hs (mem_inter.mp h).2),Nat.cast_add,Nat.cast_one,mul_add,
          mul_one,exp_add]
        ring
      rw [ite_eq_right hg,inter_insert_of_notMem (show s ∉ seen G b from fun h => hg (mem_filter.mp h).2)]
      ring
    simp [h]
  have hw' : mass Y r (insert s J) = mass Y r J - (1-exp (-r))*
      (∑ G : Graph n, if Disjoint G.val (inside s.val) then W Y r J G else 0) := by
    simp only [mass,hw,sum_sub_distrib,mul_sum]
  have hnn : 0 ≤ mass Y r J := sum_nonneg fun G _ => nn _ _ _ _
  have hx := step_sum hr hs hj
  have he : 0 ≤ 1-exp (-r) := sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))
  rw [hw']
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _) hnn)
  unfold debit
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hx he]

theorem many (hr : 0 ≤ r)
    (hj : ∀ t ∈ J, Disjoint (inside t.val) (Zigzag.holes Y)) :
    mass Y r J ≤ (fibre Y).card * exp (∑ s ∈ J, debit Y r s) := by
  induction J using Finset.induction_on with
  | empty =>
    simp [mass,W,fibre]
  | @insert s J hs ih =>
    have hh := fun t ht => hj t (mem_insert_of_mem ht)
    rw [sum_insert hs,add_comm,exp_add,← mul_assoc]
    exact (one hr hs hh).trans (mul_le_mul_of_nonneg_right (ih hh) (exp_pos _).le)
#print axioms many
end Laplace

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Laplace
open Residue
variable {n a b : ℕ} {Y : Finset (Label n a)} {J : Finset (Label n b)}
  {s t : Label n b} {G : Graph n} {E : ER.Edges n} {r : ℝ}

def neutral (Y : Finset (Label n a)) (E : ER.Edges n) (b : ℕ) :=
  univ.filter (fun t : Label n b => Disjoint (inside t.val) (Zigzag.holes Y ∪ E))

theorem forced (Y : Finset (Label n a)) (he : E ⊆ ER.pairs n)
    (hr : 0 ≤ r) (U : Finset (Label n b)) (hb : 2 ≤ b)
    (hu : ∀ t ∈ U, inside t.val ⊆ E) :
    (∑ G ∈ fibre Y, if Disjoint G.val E then exp (-r*((seen G b).card:ℝ)) else 0) ≤
      exp (-r*(U.card:ℝ))*((fibre Y).card *
        exp (∑ s ∈ neutral Y E b, debit Y r s) / 2^(E \ Zigzag.holes Y).card) := by
  let J := neutral Y E b
  let D := E \ Zigzag.holes Y
  have hd : Disjoint D (Zigzag.holes Y) := disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 h'
  have hj : ∀ t ∈ J, Disjoint (inside t.val) (Zigzag.holes Y) := fun _ h =>
    (mem_filter.mp h).2.mono_right subset_union_left
  have hh : Disjoint U J := by
    refine disjoint_left.mpr fun t ht h => ?_
    have hp : 0 < (inside t.val).card := by
      rw [inside_size,(mem_powersetCard.mp t.property).2]
      exact Nat.choose_pos hb
    obtain ⟨e,he'⟩ := card_pos.mp hp
    exact disjoint_left.mp (mem_filter.mp h).2 he' (mem_union_right _ (hu t ht he'))
  have hx := (absence hr J (sdiff_subset.trans he) hd).trans
    (div_le_div_of_nonneg_right (many hr hj) (by positivity))
  apply le_trans _ (mul_le_mul_of_nonneg_left hx (exp_pos _).le)
  rw [fibre,sum_filter,mul_sum]
  apply sum_le_sum
  intro G _
  by_cases hg : seen G a = Y
  · rw [ite_eq_left hg]
    by_cases h : Disjoint G.val E
    · have hD : Disjoint G.val D := h.mono_right sdiff_subset
      rw [ite_eq_left h,ite_eq_left hD,W,ite_eq_left hg,← exp_add,← mul_add]
      apply exp_le_exp.mpr
      apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hr)
      rw [← Nat.cast_add,Nat.cast_le,← card_union_of_disjoint (hh.mono_right inter_subset_right)]
      exact card_le_card (union_subset
        (fun t ht => mem_filter.mpr ⟨mem_univ _,h.mono_right (hu _ ht)⟩) inter_subset_left)
    rw [ite_eq_right h]
    exact mul_nonneg (exp_pos _).le (by split;exact nn _ _ _ _;exact le_rfl)
  simp [hg,W]
#print axioms forced
end Laplace

end Response.Zigzag.Replica
end
