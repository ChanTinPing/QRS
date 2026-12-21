module

public import Codegree
public import CodegreeAsymptotic
public import CodegreeDistinctOverlap
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic
@[expose] public section

open scoped BigOperators
open Filter Topology
open JSP960.CodegreeDistinctOverlap

/-!
# Conditional moment assembly for the terminal maximum codegree

The survival assumptions are pointwise probabilities for genuine single
and paired book queries. This module groups actual book pairs, verifies
the finite moment bounds, and inserts them into the limiting thresholds.
It does not prove the three process-specific relative survival inputs.
-/

namespace JSP960.CodegreeMomentAssembly

noncomputable section

/-- A finite outcome law. This also covers arbitrary rational transition
weights without requiring a list of equal-probability outcomes. -/
structure OutcomeLaw (W : Type*) where
  outcomes : Finset W
  weight : W → ℝ
  weight_nonneg : ∀ w ∈ outcomes, 0 ≤ weight w
  total : ∑ w ∈ outcomes, weight w = 1

def bit (b : Bool) : ℝ := if b then 1 else 0

private theorem bit_nonneg (b : Bool) : 0 ≤ bit b := by cases b <;> simp [bit]

private theorem bit_le_one (b : Bool) : bit b ≤ 1 := by cases b <;> simp [bit]

private theorem bit_mul (a b : Bool) : bit a * bit b = bit (a && b) := by
  cases a <;> cases b <;> simp [bit]

def prob {W : Type*} (D : OutcomeLaw W) (P : W → Bool) : ℝ :=
  ∑ w ∈ D.outcomes, D.weight w * bit (P w)

def score {W B : Type*} (books : Finset B) (hit : W → B → Bool) (w : W) : ℝ :=
  ∑ b ∈ books, bit (hit w b)

def first {W B : Type*} (D : OutcomeLaw W) (books : Finset B) (hit : W → B → Bool) : ℝ :=
  ∑ w ∈ D.outcomes, D.weight w * score books hit w

def second {W B : Type*} (D : OutcomeLaw W) (books : Finset B) (hit : W → B → Bool) : ℝ :=
  ∑ w ∈ D.outcomes, D.weight w * (score books hit w)^2

def hitProb {W B : Type*} (D : OutcomeLaw W) (books : Finset B)
    (hit : W → B → Bool) : ℝ :=
  ∑ w ∈ D.outcomes, if 0 < score books hit w then D.weight w else 0

theorem hitProb_mem_Icc {W B : Type*} (D : OutcomeLaw W) (books : Finset B)
    (hit : W → B → Bool) : 0 ≤ hitProb D books hit ∧ hitProb D books hit ≤ 1 := by
  unfold hitProb
  constructor
  · exact Finset.sum_nonneg fun w hw => by
      split
      · exact D.weight_nonneg w hw
      · exact le_rfl
  · rw [← D.total]
    exact Finset.sum_le_sum fun w hw => by
      split
      · exact le_rfl
      · exact D.weight_nonneg w hw

theorem first_eq_query_sum {W B : Type*} (D : OutcomeLaw W) (books : Finset B)
    (hit : W → B → Bool) :
    first D books hit = ∑ b ∈ books, prob D (fun w => hit w b) := by
  unfold first score prob
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]

theorem second_eq_pair_query_sum {W B : Type*} (D : OutcomeLaw W) (books : Finset B)
    (hit : W → B → Bool) :
    second D books hit =
      ∑ b ∈ books, ∑ c ∈ books, prob D (fun w => hit w b && hit w c) := by
  unfold second score prob
  have hp (w : W) :
      D.weight w * (∑ b ∈ books, bit (hit w b))^2 =
        ∑ b ∈ books, ∑ c ∈ books, D.weight w * bit (hit w b && hit w c) := by
    rw [pow_two, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [bit_mul]
  simp only [hp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]

/-- Finite weighted second moment: no independence assumption is used. -/
theorem second_moment_hit {W B : Type*} (D : OutcomeLaw W) (books : Finset B)
    (hit : W → B → Bool) :
    (first D books hit)^2 ≤ hitProb D books hit * second D books hit := by
  let S : W → ℝ := score books hit
  let f : W → ℝ := fun w => if 0 < S w then Real.sqrt (D.weight w) else 0
  let g : W → ℝ := fun w => Real.sqrt (D.weight w) * S w
  have hS (w : W) : 0 ≤ S w := Finset.sum_nonneg fun b _ => bit_nonneg (hit w b)
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq D.outcomes f g
  have h1 : (∑ w ∈ D.outcomes, f w * g w) = first D books hit := by
    apply Finset.sum_congr rfl
    intro w hw
    have hW := Real.sq_sqrt (D.weight_nonneg w hw)
    change (if 0 < S w then Real.sqrt (D.weight w) else 0) * (Real.sqrt (D.weight w) * S w) =
      D.weight w * S w
    split
    · rw [← mul_assoc, ← pow_two, hW]
    · have hs : S w = 0 := le_antisymm (le_of_not_gt ‹¬0 < S w›) (hS w)
      simp [hs]
  have h2 : (∑ w ∈ D.outcomes, (f w)^2) = hitProb D books hit := by
    apply Finset.sum_congr rfl
    intro w hw
    change (if 0 < S w then Real.sqrt (D.weight w) else 0)^2 =
      if 0 < S w then D.weight w else 0
    split
    · exact Real.sq_sqrt (D.weight_nonneg w hw)
    · norm_num
  have h3 : (∑ w ∈ D.outcomes, (g w)^2) = second D books hit := by
    apply Finset.sum_congr rfl
    intro w hw
    change (Real.sqrt (D.weight w) * S w)^2 = D.weight w * (S w)^2
    rw [mul_pow, Real.sq_sqrt (D.weight_nonneg w hw)]
  rwa [h1, h2, h3] at hCS

theorem hitProb_le_first {W B : Type*} (D : OutcomeLaw W) (books : Finset B)
    (hit : W → B → Bool) : hitProb D books hit ≤ first D books hit := by
  apply Finset.sum_le_sum
  intro w hw
  have hW := D.weight_nonneg w hw
  change (if 0 < score books hit w then D.weight w else 0) ≤
    D.weight w * score books hit w
  split
  · have hwBook : ∃ b ∈ books, hit w b = true := by
      by_contra! hf
      have h0 : score books hit w = 0 := Finset.sum_eq_zero (fun b hb => by simp [bit, hf b hb])
      linarith
    obtain ⟨b, hb, hhit⟩ := hwBook
    have hB : bit (hit w b) ≤ score books hit w :=
      Finset.single_le_sum (fun a _ => bit_nonneg (hit w a)) hb
    simp [bit, hhit] at hB
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hB hW
  · exact mul_nonneg hW (Finset.sum_nonneg fun b _ => bit_nonneg (hit w b))

end

end JSP960.CodegreeMomentAssembly

namespace JSP960.CodegreeMomentAssembly

noncomputable section
open scoped BigOperators
open JSP960.CodegreeDistinctOverlap

abbrev Book (V : Type) := Sigma (fun _ : Finset V => Finset V)

/-- Projection of the common anchor and the three remaining profile indices. -/
def sharedEdges {V : Type} [DecidableEq V] (A S : Finset V) (b : Book V) : ℕ :=
  let d := overlapCoordinates A S b
  d.1*d.2.2.2 + d.2.1*d.2.2.1

def overlapSize {V : Type} [DecidableEq V] (A S : Finset V) (b : Book V) : ℕ :=
  let d := overlapCoordinates A S b
  d.1+d.2.1+d.2.2.1+d.2.2.2

def overlapAt {V : Type} [DecidableEq V] (U A S : Finset V) (k t : ℕ) :
    Finset (Book V) :=
  (allSecondBooks U k).filter (fun b => (overlapCoordinates A S b).1 = t ∧
    0 < overlapSize A S b)

private theorem card_universe_sdiff {V : Type} [DecidableEq V] {U A : Finset V}
    (hAU : A ⊆ U) : (U \ A).card = U.card - A.card := by
  have h := Finset.card_sdiff_add_card_inter U A
  rw [Finset.inter_eq_right.mpr hAU] at h
  omega

theorem mem_books {V : Type} [DecidableEq V] {U : Finset V} {k : ℕ} {b : Book V} :
    b ∈ allSecondBooks U k ↔
      (b.1 ⊆ U ∧ b.1.card = 2) ∧ (b.2 ⊆ U \ b.1 ∧ b.2.card = k) := by
  simp only [allSecondBooks, Finset.mem_sigma, Finset.mem_powersetCard]

theorem card_books {V : Type} [DecidableEq V] (U : Finset V) (k : ℕ) :
    (allSecondBooks U k).card = U.card.choose 2 * (U.card-2).choose k := by
  rw [allSecondBooks, Finset.card_sigma]
  calc
    _ = ∑ b ∈ U.powersetCard 2, (U.card-2).choose k := by
      refine Finset.sum_congr rfl fun b hb => ?_
      obtain ⟨hU, hB⟩ := Finset.mem_powersetCard.mp hb
      rw [Finset.card_powersetCard, card_universe_sdiff hU, hB]
    _ = _ := by simp

private theorem fiber_membership {V : Type} [DecidableEq V] (U A S : Finset V) (k t u v ell : ℕ)
    (b : Book V) :
    (b ∈ overlapAt U A S k t ∧ (overlapCoordinates A S b).2 = (u,v,ell)) ↔
      b ∈ countedBookProfile U A S k t u v ell ∧ 0 < t+u+v+ell := by
  rw [countedBookProfile_is_fiber, overlapAt, Finset.mem_filter, Finset.mem_filter, overlapSize]
  rcases h : overlapCoordinates A S b with ⟨t',u',v',ell'⟩
  simp only [Prod.mk.injEq] at *
  constructor
  · rintro ⟨⟨hb, ht, hp⟩, hu, hv, he⟩
    exact ⟨⟨hb, ht, hu, hv, he⟩, by simpa [ht, hu, hv, he] using hp⟩
  · rintro ⟨⟨hb, ht, hu, hv, he⟩, hp⟩
    exact ⟨⟨hb, ht, by simpa [ht, hu, hv, he] using hp⟩, hu, hv, he⟩

/-- Sum over the actual second books in the fixed-t stratum, grouped into
the exact (u,v,ell) fibers used by the distinct-anchor counting module. -/
theorem overlapAt_weight_sum {V : Type} [DecidableEq V] (U A S : Finset V)
    (hAS : Disjoint A S) (hA : A.card = 2) (hS : S.card = k)
    {t : ℕ} (ht : t ≤ 1) (q : ℝ) :
    (∑ b ∈ overlapAt U A S k t, q^(sharedEdges A S b) / ((allSecondBooks U k).card : ℝ)) =
      ∑ u ∈ Finset.range (3-t), ∑ v ∈ Finset.range (3-t), ∑ ell ∈ Finset.range (k+1),
        countedOverlapWeight U A S k q t u v ell := by
  let ix := Finset.range (3-t) ×ˢ (Finset.range (3-t) ×ˢ Finset.range (k+1))
  have hMap : ∀ b ∈ overlapAt U A S k t, (overlapCoordinates A S b).2 ∈ ix := by
    intro b hb
    rcases h : overlapCoordinates A S b with ⟨t',u,v,ell⟩
    have heq : (overlapCoordinates A S b).2 = (u,v,ell) := by rw [h]
    have hh := (fiber_membership U A S k t u v ell b).mp ⟨hb,heq⟩
    obtain ⟨ha, hbe, hc, hd⟩ := countedBookProfile_feasible U A S hAS hA hS hh.1
    change (u,v,ell) ∈ ix
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (show u < 3-t by omega),
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr (show v < 3-t by omega),
        Finset.mem_range.mpr (show ell < k+1 by omega)⟩⟩
  rw [← Finset.sum_fiberwise_of_maps_to hMap]
  unfold ix
  rw [Finset.sum_product]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_product]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro ell _
  by_cases hpos : 0 < t+u+v+ell
  · have hSet :
        {b ∈ overlapAt U A S k t | (overlapCoordinates A S b).2 = (u,v,ell)} =
          countedBookProfile U A S k t u v ell := by
      ext b
      rw [Finset.mem_filter, fiber_membership]
      simp [hpos]
    have hCard : ((allSecondBooks U k).card : ℝ) = (U.card.choose 2 : ℝ) * ((U.card-2).choose k : ℝ) := by
      exact_mod_cast card_books U k
    rw [hSet, countedOverlapWeight, ite_eq_left hpos, ← hCard]
    calc
      _ = ∑ b ∈ countedBookProfile U A S k t u v ell,
            q^(t*ell+u*v) / ((allSecondBooks U k).card : ℝ) := by
        refine Finset.sum_congr rfl fun b hb => ?_
        rw [countedBookProfile_is_fiber] at hb
        unfold sharedEdges
        rw [(Finset.mem_filter.mp hb).2]
      _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring
  · have hEmpty :
        {b ∈ overlapAt U A S k t | (overlapCoordinates A S b).2 = (u,v,ell)} = ∅ := by
      ext b
      rw [Finset.mem_filter, fiber_membership]
      simp [hpos]
    simp [hEmpty, countedOverlapWeight, hpos]

/-- Counted distinct-anchor profiles, now applied to the sum over the
actual second books rather than to a formal sum indexed by profiles. -/
theorem distinct_book_overlap_bound {V : Type} [DecidableEq V] (U A S : Finset V)
    (hAU : A ⊆ U) (hSU : S ⊆ U) (hAS : Disjoint A S)
    (hA : A.card = 2) (hS : S.card = k)
    (hn : 2*(k+1) ≤ U.card) (hk : 1 ≤ k)
    {q a : ℝ} (ha : 1 ≤ a) (hSparse : a*(2*(k : ℝ))^2 ≤ Real.sqrt U.card)
    (hq : 0 ≤ q) (hqa : q ≤ a * Real.sqrt U.card) :
    (∑ b ∈ overlapAt U A S k 0, q^(sharedEdges A S b) / ((allSecondBooks U k).card : ℝ)) +
    (∑ b ∈ overlapAt U A S k 1, q^(sharedEdges A S b) / ((allSecondBooks U k).card : ℝ))
    ≤ 13312 * a^4 * Real.exp 1 * (k : ℝ)^4/U.card := by
  rw [overlapAt_weight_sum U A S hAS hA hS (show (0:ℕ) ≤ 1 by omega),
      overlapAt_weight_sum U A S hAS hA hS (show (1:ℕ) ≤ 1 by omega)]
  exact distinct_anchor_counted_aggregate U A S hAU hSU hAS hA hS hn hk ha hSparse hq hqa k

end

end JSP960.CodegreeMomentAssembly

namespace JSP960.CodegreeMomentAssembly

noncomputable section
open scoped BigOperators
open JSP960.CodegreeAsymptotic
open JSP960.CodegreeDistinctOverlap

def sameAnchorAt {V : Type} [DecidableEq V] (U A : Finset V) (k : ℕ) :
    Finset (Book V) :=
  (allSecondBooks U k).filter (fun b => b.1 = A)

private theorem sameAnchor_sharedEdges {V : Type} [DecidableEq V] (A S : Finset V)
    (hAS : Disjoint A S) (hA : A.card = 2) (b : Book V) (hb : b.1 = A) :
    sharedEdges A S b = 2 * (b.2 ∩ S).card := by
  have hSA : S \ A = S := by
    ext x
    simp only [Finset.mem_sdiff]
    exact ⟨And.left, fun hx => ⟨hx, fun ha => Finset.disjoint_left.mp hAS ha hx⟩⟩
  simp [sharedEdges, overlapCoordinates, hb, hA, hSA]

private theorem sameAnchor_fiber_card {V : Type} [DecidableEq V] (U A S : Finset V)
    (hAU : A ⊆ U) (hSU : S ⊆ U \ A) (hA : A.card = 2) (hS : S.card = k)
    {j : ℕ} (hj : j ≤ k) :
    {b ∈ sameAnchorAt U A k | k - (b.2 ∩ S).card = j}.card ≤
      k.choose j * (U.card-2-k).choose j := by
  let src := {b ∈ sameAnchorAt U A k | k - (b.2 ∩ S).card = j}
  let dst := roleSets (U \ A) S ∅ k (k-j) 0
  have hf : ∀ b ∈ src, b.2 ∈ dst := by
    intro b hb
    obtain ⟨hB, hJ⟩ := Finset.mem_filter.mp hb
    obtain ⟨hB', hA'⟩ := Finset.mem_filter.mp hB
    obtain ⟨_, hTips, hK⟩ := mem_books.mp hB'
    rw [hA'] at hTips
    have hCard := Finset.card_le_card (Finset.inter_subset_left : b.2 ∩ S ⊆ b.2)
    have hEll : (b.2 ∩ S).card = k-j := by omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hTips,hK⟩, hEll, by simp⟩
  have hI : Set.InjOn (fun b : Book V => b.2) ↑src := by
    intro b hb c hc h
    have hba := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
    have hca := (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).2
    cases b
    cases c
    simp only at *
    subst_vars
    rfl
  have hLe := Finset.card_le_card_of_injOn (fun b : Book V => b.2) hf hI
  have hU := card_universe_sdiff hAU
  have hR := card_universe_sdiff hSU
  have hd : Disjoint S (∅ : Finset V) := by simp
  have hMaj := roleSets_card_le (U \ A) S ∅ hd k (k-j) 0
  simp only [Finset.card_empty, Nat.choose_zero_right, mul_one, Finset.union_empty,
    Nat.sub_zero, hR, hU, hA, hS] at hMaj
  rw [Nat.choose_symm hj, show k-(k-j)=j by omega] at hMaj
  exact hLe.trans hMaj

/-- The shared-anchor part of the full weighted two-book count, including
the identical second book. No enumeration step uses an independence
assumption. -/
theorem sameAnchor_weight_bound {V : Type} [DecidableEq V] (U A S : Finset V)
    (hAU : A ⊆ U) (hSU : S ⊆ U \ A) (hAS : Disjoint A S)
    (hA : A.card = 2) (hS : S.card = k) (hn : 2 < U.card)
    {p lambda0 : ℝ} (hp : 0 ≤ p) (hLam : (U.card : ℝ)*p^2 ≤ lambda0) :
    (∑ b ∈ sameAnchorAt U A k, p^(4*k-sharedEdges A S b)) ≤
      p^(2*k) * Real.exp (2 * Real.sqrt (lambda0*k)) := by
  let jOf : Book V → ℕ := fun b => k-(b.2 ∩ S).card
  have hMap : ∀ b ∈ sameAnchorAt U A k, jOf b ∈ Finset.range (k+1) := by
    intro b _
    exact Finset.mem_range.mpr (by dsimp [jOf]; omega)
  rw [← Finset.sum_fiberwise_of_maps_to hMap]
  calc
    _ ≤ ∑ j ∈ Finset.range (k+1),
          (k.choose j : ℝ)*((U.card-2-k).choose j : ℝ) * (p^(2*k)*(p^2)^j) := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' : j ≤ k := by have := Finset.mem_range.mp hj; omega
      have he (b : Book V) (hb : b ∈ {b ∈ sameAnchorAt U A k | jOf b = j}) :
          4*k - sharedEdges A S b = 2*k+2*j := by
        obtain ⟨hb', hj'⟩ := Finset.mem_filter.mp hb
        obtain ⟨hb0, hA'⟩ := Finset.mem_filter.mp hb'
        obtain ⟨_, _, hK⟩ := mem_books.mp hb0
        have ht := Finset.card_le_card (Finset.inter_subset_left : b.2 ∩ S ⊆ b.2)
        rw [sameAnchor_sharedEdges A S hAS hA b hA']
        dsimp [jOf] at hj'
        omega
      calc
        _ = ∑ b ∈ {b ∈ sameAnchorAt U A k | jOf b = j}, p^(2*k) * (p^2)^j := by
          refine Finset.sum_congr rfl fun b hb => ?_
          rw [he b hb, pow_add, pow_mul p 2 j]
        _ ≤ _ := by
          rw [Finset.sum_const, nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          simpa only [Nat.cast_mul] using
            (show ({b ∈ sameAnchorAt U A k | jOf b = j}.card : ℝ) ≤
                ((k.choose j * (U.card-2-k).choose j : ℕ) : ℝ)
              from by exact_mod_cast sameAnchor_fiber_card U A S hAU hSU hA hS hj')
    _ = p^(2*k)*∑ j ∈ Finset.range (k+1),
          (k.choose j : ℝ)*((U.card-2-k).choose j : ℝ) * (p^2)^j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ ≤ _ := by
      let N := U.card-2
      let inner := (N : ℝ)*p^2
      have hN : 0 < N := by dsimp [N]; omega
      have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
      have hInner : 0 ≤ inner := by dsimp [inner]; positivity
      have hEq : inner / (N : ℝ) = p^2 := by dsimp [inner]; field_simp
      have hs := sameAnchor_hypergeometric_sum_bound hInner hN k
      rw [hEq] at hs
      have hSmall : inner ≤ lambda0 := by
        dsimp [inner]
        have hn' : (N : ℝ) ≤ U.card := by exact_mod_cast Nat.sub_le U.card 2
        exact (mul_le_mul_of_nonneg_right hn' (sq_nonneg p)).trans hLam
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine hs.trans (Real.exp_le_exp.mpr ?_)
      exact mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hSmall (by positivity))) (by norm_num)

end

end JSP960.CodegreeMomentAssembly

namespace JSP960.CodegreeMomentAssembly

noncomputable section
open scoped BigOperators
open JSP960.CodegreeDistinctOverlap

def mass (n k : ℕ) (p : ℝ) : ℝ :=
  (n.choose 2 : ℝ) * ((n-2).choose k : ℝ) * p^(2*k)

def distinctCost (n k : ℕ) (a : ℝ) : ℝ :=
  13312 * a^4 * Real.exp 1 * (k : ℝ)^4/n

/-- The exact type of relative survival estimates used by the lower
threshold. To retain a prefix good event, pass a hit predicate already
gated by that event. -/
structure RelativeBookSurvival {W : Type*} {V : Type} [DecidableEq V]
    (D : OutcomeLaw W) (U : Finset V) (k : ℕ) (hit : W → Book V → Bool)
    (p lowerErr sepErr mult : ℝ) : Prop where
  single : ∀ b ∈ allSecondBooks U k,
    (1-lowerErr)*p^(2*k) ≤ prob D (fun w => hit w b)
  separated : ∀ b ∈ allSecondBooks U k, ∀ c ∈ allSecondBooks U k,
    overlapSize b.1 b.2 c = 0 →
    prob D (fun w => hit w b && hit w c) ≤ (1+sepErr)*p^(4*k)
  overlap : ∀ b ∈ allSecondBooks U k, ∀ c ∈ allSecondBooks U k,
    0 < overlapSize b.1 b.2 c →
    prob D (fun w => hit w b && hit w c) ≤ mult * p^(4*k-sharedEdges b.1 b.2 c)

private theorem first_mass_lower {W : Type*} {V : Type} [DecidableEq V]
    (D : OutcomeLaw W) (U : Finset V) (k : ℕ) (hit : W → Book V → Bool)
    {p d : ℝ}
    (hS : ∀ b ∈ allSecondBooks U k, (1-d)*p^(2*k) ≤ prob D (fun w => hit w b)) :
    (1-d)*mass U.card k p ≤ first D (allSecondBooks U k) hit := by
  rw [first_eq_query_sum]
  calc
    _ = ∑ _b ∈ allSecondBooks U k, (1-d)*p^(2*k) := by
      simp only [Finset.sum_const, nsmul_eq_mul, mass, card_books, Nat.cast_mul]
      ring
    _ ≤ _ := Finset.sum_le_sum hS

theorem first_mass_upper {W : Type*} {V : Type} [DecidableEq V]
    (D : OutcomeLaw W) (U : Finset V) (k : ℕ) (hit : W → Book V → Bool)
    {p d : ℝ}
    (hS : ∀ b ∈ allSecondBooks U k, prob D (fun w => hit w b) ≤ (1+d)*p^(2*k)) :
    first D (allSecondBooks U k) hit ≤ (1+d)*mass U.card k p := by
  rw [first_eq_query_sum]
  calc
    _ ≤ ∑ _b ∈ allSecondBooks U k, (1+d)*p^(2*k) := Finset.sum_le_sum hS
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, mass, card_books, Nat.cast_mul]
      ring

private theorem other_anchor_bound {V : Type} [DecidableEq V] (A : Finset V)
    (hA : A.card = 2) (b : Book V) (hB : b.1.card = 2) (h : b.1 ≠ A) :
    (b.1 ∩ A).card ≤ 1 := by
  have h' := (distinct_anchors_iff_shared_lt_two b.1 A hB hA).mp h
  omega

private theorem distinct_shared_edges_le {V : Type} [DecidableEq V] (U A S : Finset V)
    (hA : A.card = 2) (hk : 2 ≤ k) {t : ℕ} (ht : t ≤ 1)
    (b : Book V) (hb : b ∈ overlapAt U A S k t) :
    sharedEdges A S b ≤ 4*k := by
  obtain ⟨hw, hT, _⟩ := Finset.mem_filter.mp hb
  have hw' := mem_books.mp hw
  have hEll : (b.2 ∩ (S \ b.1)).card ≤ k :=
    (Finset.card_le_card Finset.inter_subset_left).trans hw'.2.2.le
  have hU : (b.2 ∩ (A \ b.1)).card ≤ 2 :=
    (Finset.card_le_card ((Finset.inter_subset_right).trans (Finset.sdiff_subset :
      A \ b.1 ⊆ A))).trans hA.le
  have hV : (b.1 ∩ S).card ≤ 2 :=
    (Finset.card_le_card Finset.inter_subset_left).trans hw'.1.2.le
  have hUV := Nat.mul_le_mul hU hV
  have hT' : (b.1 ∩ A).card = t := hT
  have hTE := Nat.mul_le_mul ht hEll
  unfold sharedEdges overlapCoordinates
  simp only []
  rw [hT']
  omega

private theorem pow_rescale {p : ℝ} (hp : 0 < p) {a b : ℕ} (h : b ≤ a) :
    p^(a-b) = p^a * (p⁻¹)^b := by
  rw [pow_sub₀ _ hp.ne' h, inv_pow]

/-- Book second moment assembled from the three relative survival inputs.
The distinct-anchor contribution is an actual weighted counted-book
sum; the shared-anchor diagonal is bounded separately. -/
theorem book_moments_from_relative_survival {W : Type*} {V : Type} [DecidableEq V]
    (D : OutcomeLaw W) (U : Finset V) (k : ℕ) (hit : W → Book V → Bool)
    {p lowerErr sepErr mult a lambda0 : ℝ}
    (hp : 0 < p) (hSep : 0 ≤ sepErr) (hMult : 0 ≤ mult)
    (ha : 1 ≤ a) (hq : p⁻¹ ≤ a * Real.sqrt U.card)
    (hk : 2 ≤ k) (hn : 2*(k+1) ≤ U.card)
    (hSparse : a*(2*(k : ℝ))^2 ≤ Real.sqrt U.card)
    (hLam : (U.card : ℝ)*p^2 ≤ lambda0)
    (h : RelativeBookSurvival D U k hit p lowerErr sepErr mult) :
    (1-lowerErr)*mass U.card k p ≤ first D (allSecondBooks U k) hit ∧
    second D (allSecondBooks U k) hit ≤
      (1+sepErr+mult*distinctCost U.card k a)*(mass U.card k p)^2 +
        mult*mass U.card k p * Real.exp (2*Real.sqrt (lambda0*k)) := by
  refine ⟨first_mass_lower D U k hit h.single, ?_⟩
  rw [second_eq_pair_query_sum]
  let books := allSecondBooks U k
  let M : ℝ := books.card
  have hM : 0 < M := by
    dsimp [M, books]
    rw [card_books, Nat.cast_mul]
    have h1 : (0 : ℝ) < U.card.choose 2 := by
      exact_mod_cast Nat.choose_pos (show 2 ≤ U.card by omega)
    have h2 : (0 : ℝ) < (U.card-2).choose k := by
      exact_mod_cast Nat.choose_pos (show k ≤ U.card-2 by omega)
    positivity
  have hm : mass U.card k p = M*p^(2*k) := by simp [mass, M, books, card_books, Nat.cast_mul]
  let R := (1+sepErr)*p^(4*k)
  let E := Real.exp (2*Real.sqrt (lambda0*k))
  let d := distinctCost U.card k a
  let q := p⁻¹
  have hq0 : 0 ≤ q := (inv_pos.mpr hp).le
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hFixed (b : Book V) (hb : b ∈ books) :
      (∑ c ∈ books, prob D (fun w => hit w b && hit w c)) ≤
        M*R + mult*p^(2*k)*E + (mult*p^(4*k)*M)*d := by
    obtain ⟨⟨hAU,hA⟩,hSU,hS⟩ := mem_books.mp hb
    have hSU' : b.2 ⊆ U := hSU.trans Finset.sdiff_subset
    have hAS : Disjoint b.1 b.2 :=
      Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp (hSU h2)).2 h1
    let f : Book V → ℝ := fun c => mult*p^(4*k-sharedEdges b.1 b.2 c)
    have hF (c : Book V) : 0 ≤ f c := by dsimp [f]; positivity
    have hSub (t : ℕ) (ht : t ≤ 1) :
        (∑ c ∈ overlapAt U b.1 b.2 k t, f c) =
          (mult*p^(4*k)*M) *
            (∑ c ∈ overlapAt U b.1 b.2 k t, q^(sharedEdges b.1 b.2 c)/M) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c hc => ?_
      dsimp [f]
      rw [pow_rescale hp (distinct_shared_edges_le U b.1 b.2 hA hk ht c hc)]
      change mult * (p^(4*k) * p⁻¹^(sharedEdges b.1 b.2 c)) =
        mult*p^(4*k)*M*(p⁻¹^(sharedEdges b.1 b.2 c)/M)
      field_simp [hM.ne']
    have hSame : (∑ c ∈ sameAnchorAt U b.1 k, f c) ≤ mult*p^(2*k)*E := by
      have hh := sameAnchor_weight_bound U b.1 b.2 hAU hSU hAS hA hS (show 2 < U.card by omega)
        hp.le hLam
      dsimp only [f, E]
      rw [← Finset.mul_sum, mul_assoc]
      exact mul_le_mul_of_nonneg_left hh hMult
    have hDiff :
        (∑ c ∈ overlapAt U b.1 b.2 k 0, f c) + (∑ c ∈ overlapAt U b.1 b.2 k 1, f c) ≤
          (mult*p^(4*k)*M)*d := by
      rw [hSub 0 (by omega), hSub 1 (by omega), ← mul_add]
      exact mul_le_mul_of_nonneg_left
        (distinct_book_overlap_bound U b.1 b.2 hAU hSU' hAS hA hS
          hn (by omega) ha hSparse hq0 hq) (by positivity)
    have hPoint : ∀ c ∈ books,
        prob D (fun w => hit w b && hit w c) ≤
          R + (if c.1 = b.1 then f c else 0) +
          (if (overlapCoordinates b.1 b.2 c).1 = 0 ∧ 0 < overlapSize b.1 b.2 c then f c else 0) +
          (if (overlapCoordinates b.1 b.2 c).1 = 1 ∧ 0 < overlapSize b.1 b.2 c then f c else 0) := by
      intro c hc
      let T := (overlapCoordinates b.1 b.2 c).1
      let z := overlapSize b.1 b.2 c
      have h1 : (if c.1=b.1 then f c else 0) ≥ 0 := by split <;> positivity
      have h2 : (if T=0 ∧ 0<z then f c else 0) ≥ 0 := by split <;> positivity
      have h3 : (if T=1 ∧ 0<z then f c else 0) ≥ 0 := by split <;> positivity
      change prob D (fun w => hit w b && hit w c) ≤
        R + (if c.1=b.1 then f c else 0) + (if T=0 ∧ 0<z then f c else 0) +
          (if T=1 ∧ 0<z then f c else 0)
      by_cases hz : z=0
      · have hh : prob D (fun w => hit w b && hit w c) ≤ R := h.separated b hb c hc hz
        exact hh.trans (by linarith)
      · have hz' : 0 < z := Nat.pos_of_ne_zero hz
        have hpQ : prob D (fun w => hit w b && hit w c) ≤ f c := h.overlap b hb c hc hz'
        apply hpQ.trans
        by_cases hs : c.1 = b.1
        · rw [ite_eq_left hs]
          linarith
        · have hC := (mem_books.mp hc).1.2
          have hT : T ≤ 1 := other_anchor_bound b.1 hA c hC hs
          rcases Nat.eq_zero_or_pos T with he | he
          · rw [ite_eq_left (show T=0 ∧ 0<z from ⟨he,hz'⟩)]
            linarith
          · have he' : T=1 := by omega
            rw [ite_eq_left (show T=1 ∧ 0<z from ⟨he',hz'⟩)]
            linarith
    calc
      _ ≤ ∑ c ∈ books,
        (R + (if c.1 = b.1 then f c else 0) +
          (if (overlapCoordinates b.1 b.2 c).1 = 0 ∧ 0 < overlapSize b.1 b.2 c then f c else 0) +
          (if (overlapCoordinates b.1 b.2 c).1 = 1 ∧ 0 < overlapSize b.1 b.2 c then f c else 0)) :=
            Finset.sum_le_sum hPoint
      _ = M*R + (∑ c ∈ sameAnchorAt U b.1 k, f c) +
          (∑ c ∈ overlapAt U b.1 b.2 k 0, f c) + (∑ c ∈ overlapAt U b.1 b.2 k 1, f c) := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_filter,
            M, books, overlapAt, sameAnchorAt]
      _ ≤ _ := by linarith
  calc
    _ ≤ ∑ _b ∈ books, (M*R + mult*p^(2*k)*E + (mult*p^(4*k)*M)*d) := Finset.sum_le_sum hFixed
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, hm]
      change M*(M*((1+sepErr)*p^(4*k)) + mult*p^(2*k)*E + (mult*p^(4*k)*M)*d) =
        (1+sepErr+mult*d)*(M*p^(2*k))^2 + mult*(M*p^(2*k))*E
      have hPow : p^(4*k) = (p^(2*k))^2 := by rw [← pow_mul]; congr 1; omega
      rw [hPow]
      ring

end

end JSP960.CodegreeMomentAssembly

namespace JSP960.CodegreeMomentAssembly

noncomputable section
open scoped BigOperators Topology
open JSP960.CodegreeAsymptotic

private theorem bookMass_positive {lambda0 : ℝ} (hl : 0 < lambda0) {n : ℕ} (hn : 0 < n)
    (k : ℕ → ℕ) : 0 < bookMass lambda0 k n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hf : (0 : ℝ) < (k n).factorial := by exact_mod_cast Nat.factorial_pos _
  unfold bookMass
  positivity

private theorem mass_eq_exact_bookMass {p lambda0 : ℝ} {n : ℕ} (k : ℕ → ℕ)
    (h : p^2 = lambda0/n) :
    mass n (k n) p = exactBookMass lambda0 k n := by
  rw [mass, exactBookMass, pow_mul p 2, h]

private theorem tip_threshold_size {c a : ℝ} (hc : 0 < c) (ha : 1 ≤ a) :
    ∀ᶠ n : ℕ in atTop, 2 ≤ tipCount c n ∧ 2*(tipCount c n+1) ≤ n ∧
      a*(2*(tipCount c n : ℝ))^2 ≤ Real.sqrt n := by
  have hh := tipCount_mul_log_div_log hc
  have hK := hh.eventually (Ioi_mem_nhds hc)
  have oneRate : Tendsto (fun n : ℕ => Real.log (1 : ℝ)/Real.log (n : ℝ)) atTop (𝓝 0) := by
    simp
  have hZero :
      Tendsto (fun n : ℕ => (tipCount c n : ℝ)^4/n) atTop (𝓝 0) := by
    simpa using (distinct_anchor_budget_vanishes hc (fun _ => 1)
      (Filter.Eventually.of_forall (fun _ => by norm_num)) oneRate)
  have h1 := hZero.eventually (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1))
  have h2 := (hZero.const_mul (16*a^2)).eventually
    (Iio_mem_nhds (show (16*a^2)*0 < (1 : ℝ) by norm_num))
  filter_upwards [hK, h1, h2, eventually_gt_atTop (0 : ℕ)] with n ht hA hB hn
  have hK' : 2 ≤ tipCount c n := by
    by_contra hh
    have he : tipCount c n = 0 ∨ tipCount c n = 1 := by omega
    change 0 < (tipCount c n : ℝ)*Real.log (tipCount c n : ℝ)/Real.log (n : ℝ) at ht
    rcases he with h|h <;> simp [h] at ht
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  have hK2 : (2 : ℝ) ≤ tipCount c n := by exact_mod_cast hK'
  have hPow : (tipCount c n : ℝ)^4 < n := by simpa using (div_lt_iff₀ hN).1 hA
  have hBl : (16*a^2)*((tipCount c n : ℝ)^4/n) < 1 := hB
  have hSq : (a*(2*(tipCount c n : ℝ))^2)^2 ≤ n := by
    have hMul : (16*a^2)*(tipCount c n : ℝ)^4 < (n : ℝ) := by
      rw [← mul_div_assoc] at hBl
      simpa using (div_lt_iff₀ hN).1 hBl
    calc
      _ = (16*a^2)*(tipCount c n : ℝ)^4 := by ring
      _ ≤ _ := hMul.le
  refine ⟨hK', ?_, (Real.le_sqrt (by positivity) hN.le).2 hSq⟩
  have hS : (2 : ℝ)*((tipCount c n : ℝ)+1) ≤ (n : ℝ) := by
    have hSq1 : (tipCount c n : ℝ)^2 ≥ 2*(tipCount c n : ℝ) := by nlinarith
    have hSq2 : (tipCount c n : ℝ)^4 ≥ (tipCount c n : ℝ)^2+2 := by nlinarith
    linarith
  exact_mod_cast hS

private theorem log_scale_constant {f : ℕ → ℝ} {C : ℝ} (hC : 0 < C)
    (hPos : ∀ᶠ n in atTop, 0 < f n)
    (hRate : Tendsto (fun n : ℕ => Real.log (f n)/Real.log (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => Real.log (C * f n)/Real.log (n : ℝ)) atTop (𝓝 0) := by
  have hnLog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun n : ℕ => Real.log C / Real.log (n : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hnLog).const_mul (Real.log C)
  have hs : Tendsto (fun n : ℕ => Real.log C / Real.log (n : ℝ) +
      Real.log (f n) / Real.log (n : ℝ)) atTop (𝓝 0) := by simpa using ht.add hRate
  refine hs.congr' ?_
  filter_upwards [hPos] with n hn
  rw [Real.log_mul hC.ne' hn.ne', add_div]

/-- Lower threshold at a fixed coefficient c<2, from the actual finite
probability law's three relative book-event estimates. The size and
normalization bridges are supplied by the preceding modules. -/
theorem lower_threshold_of_relative_survival
    {W : ℕ → Type*} {V : ℕ → Type} [∀ n, DecidableEq (V n)]
    {c lambda0 a : ℝ} (hc : 0 < c) (hc2 : c < 2) (hl : 0 < lambda0)
    (ha : 1 ≤ a)
    (D : ∀ n, OutcomeLaw (W n)) (U : ∀ n, Finset (V n))
    (hCard : ∀ n, (U n).card = n)
    (hit : ∀ n, W n → Book (V n) → Bool)
    (p lowerErr sepErr mult : ℕ → ℝ)
    (hP : ∀ᶠ n in atTop, 0 < p n ∧ (p n)^2 = lambda0/n ∧ (p n)⁻¹ ≤ a*Real.sqrt n)
    (hSep : ∀ᶠ n in atTop, 0 ≤ sepErr n)
    (hMult : ∀ᶠ n in atTop, 0 < mult n)
    (hLowRate : Tendsto lowerErr atTop (𝓝 0))
    (hSepRate : Tendsto sepErr atTop (𝓝 0))
    (hMultRate : Tendsto (fun n : ℕ => Real.log (mult n)/Real.log (n : ℝ)) atTop (𝓝 0))
    (hSurvival : ∀ᶠ n in atTop,
      RelativeBookSurvival (D n) (U n) (tipCount c n) (hit n)
        (p n) (lowerErr n) (sepErr n) (mult n)) :
    Tendsto (fun n => hitProb (D n) (allSecondBooks (U n) (tipCount c n)) (hit n))
      atTop (𝓝 1) := by
  let K := tipCount c
  let mu := bookMass lambda0 K
  let exactMu := exactBookMass lambda0 K
  let r : ℕ → ℝ := fun n => exactMu n / mu n
  let low : ℕ → ℝ := fun n => 1 - (1-lowerErr n)*r n
  let sep : ℕ → ℝ := fun n => |(1+sepErr n)*(r n)^2 - 1|
  let L : ℕ → ℝ := fun n => 4*mult n
  let F : ℕ → ℝ := fun n => first (D n) (allSecondBooks (U n) (K n)) (hit n)
  let H : ℕ → ℝ := fun n => second (D n) (allSecondBooks (U n) (K n)) (hit n)
  let Q : ℕ → ℝ := fun n => hitProb (D n) (allSecondBooks (U n) (K n)) (hit n)
  have hr : Tendsto r atTop (𝓝 1) := exactBookMass_relative hc hl
  have hLT : Tendsto low atTop (𝓝 0) := by
    simpa [low] using ((hLowRate.const_sub (1 : ℝ)).mul hr).const_sub (1 : ℝ)
  have hST : Tendsto sep atTop (𝓝 0) := by
    simpa [sep] using (((hSepRate.const_add (1 : ℝ)).mul (hr.pow 2)).sub_const (1 : ℝ)).abs
  have hLN : ∀ᶠ n in atTop, 0 < L n := hMult.mono fun n hn => mul_pos (by norm_num) hn
  have hLR : Tendsto (fun n : ℕ => Real.log (L n)/Real.log (n : ℝ)) atTop (𝓝 0) :=
    log_scale_constant (by norm_num) hMult hMultRate
  have hMuPos : ∀ᶠ n in atTop, 0 < mu n :=
    (eventually_gt_atTop (0 : ℕ)).mono fun n hn => bookMass_positive hl hn K
  have hREq : ∀ᶠ n in atTop, exactMu n = r n * mu n :=
    hMuPos.mono (fun n hn => (div_mul_cancel₀ _ hn.ne').symm)
  have hFinEq : ∀ᶠ n in atTop, mass (U n).card (K n) (p n) = exactMu n := by
    filter_upwards [hP] with n hp
    rw [hCard]
    exact mass_eq_exact_bookMass K hp.2.1
  have hFirst : ∀ᶠ n in atTop, (1-low n)*mu n ≤ F n := by
    filter_upwards [hSurvival, hREq, hFinEq] with n hs hrN hf
    have hFirst := first_mass_lower (D n) (U n) (K n) (hit n) hs.single
    rw [hf, hrN] at hFirst
    calc
      _ = (1-lowerErr n)*(r n*mu n) := by dsimp [low]; ring
      _ ≤ _ := hFirst
  have hRUp := hr.eventually (Iio_mem_nhds (show (1 : ℝ) < 2 by norm_num))
  have hRLow := hr.eventually (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  let C := 2*Real.sqrt lambda0
  have hSecond : ∀ᶠ n in atTop,
      H n ≤ (1 + (sep n + (13312*a^4*Real.exp 1) *
        (L n * (K n : ℝ)^4/n) + L n * Real.exp (C*Real.sqrt (K n : ℝ)) / mu n)) *
        (mu n)^2 := by
    filter_upwards [tip_threshold_size hc ha, hP, hSep, hMult, hSurvival, hFinEq, hREq,
        hRUp, hRLow, hMuPos, eventually_gt_atTop (0 : ℕ)] with
        n hk hp hs hm hv hf he hu hrl hmu hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hu' : r n < 2 := hu
    have hrl' : 0 < r n := hrl
    have hInv : (p n)⁻¹ ≤ a*Real.sqrt (U n).card := by rw [hCard]; exact hp.2.2
    have hSize : 2*(K n+1) ≤ (U n).card := by rw [hCard]; exact hk.2.1
    have hSparse : a*(2*(K n : ℝ))^2 ≤ Real.sqrt (U n).card := by rw [hCard]; exact hk.2.2
    have hCal : ((U n).card : ℝ)*(p n)^2 ≤ lambda0 := by
      rw [hCard, hp.2.1]
      field_simp [hn'.ne']
      exact le_rfl
    have hSplit := (book_moments_from_relative_survival (D n) (U n) (K n) (hit n)
      hp.1 hs hm.le ha hInv hk.1 hSize hSparse hCal hv).2
    rw [hf, he, hCard] at hSplit
    have hRoot :
        2*Real.sqrt (lambda0*(K n : ℝ)) = C*Real.sqrt (K n : ℝ) := by
      rw [Real.sqrt_mul hl.le, mul_assoc]
    rw [hRoot] at hSplit
    let E := Real.exp (C*Real.sqrt (K n : ℝ))
    let d := distinctCost n (K n) a
    have hD : 0 ≤ d := by dsimp [d, distinctCost]; positivity
    have hSepn : (1+sepErr n)*(r n)^2 ≤ 1+sep n := by
      dsimp [sep]
      linarith [le_abs_self ((1+sepErr n)*(r n)^2-1)]
    have hR2 : (r n)^2 ≤ 4 := by nlinarith
    have hDR : mult n*d*(r n)^2 ≤ L n*d := by
      calc
        _ ≤ mult n*d*4 := mul_le_mul_of_nonneg_left hR2 (mul_nonneg hm.le hD)
        _ = _ := by dsimp [L]; ring
    have hLR : mult n*r n ≤ L n := by
      dsimp [L]
      rw [mul_comm (4 : ℝ) (mult n)]
      apply mul_le_mul_of_nonneg_left _ hm.le
      linarith
    calc
      H n ≤ (1+sepErr n+mult n*d)*(r n*mu n)^2 + mult n*(r n*mu n)*E := hSplit
      _ = ((1+sepErr n)*(r n)^2+mult n*d*(r n)^2)*(mu n)^2 +
          (mult n*r n)*mu n*E := by ring
      _ ≤ (1+sep n+L n*d)*(mu n)^2 + L n*mu n*E := by
        exact add_le_add
          (mul_le_mul_of_nonneg_right (add_le_add hSepn hDR) (sq_nonneg _))
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLR hmu.le)
            (Real.exp_nonneg _))
      _ = _ := by dsimp [d, distinctCost, E]; field_simp [hmu.ne']; ring
  exact lower_probability_tendsto_one_of_book_moments hc hc2 hl C
    (show 0 ≤ (13312*a^4*Real.exp 1) by positivity) L F H Q low sep
    hLN hLR hLT hST (Filter.Eventually.of_forall fun _ => abs_nonneg _)
    (Filter.Eventually.of_forall fun n => hitProb_mem_Icc (D n) _ _)
    hFirst hSecond (Filter.Eventually.of_forall fun n => second_moment_hit (D n) _ _)

end

end JSP960.CodegreeMomentAssembly

namespace JSP960.CodegreeMomentAssembly

noncomputable section
open scoped BigOperators Topology
open JSP960.CodegreeAsymptotic
open JSP960.CodegreeDistinctOverlap

def gateHit {W B : Type*} (good : W → Bool) (hit : W → B → Bool) : W → B → Bool :=
  fun w b => good w && hit w b

/-- The good-prefix gate can remove positive outcomes only on its
complement. -/
theorem hitProb_le_gated_plus_bad {W B : Type*} (D : OutcomeLaw W) (books : Finset B)
    (good : W → Bool) (hit : W → B → Bool) :
    hitProb D books hit ≤ prob D (fun w => !good w) + hitProb D books (gateHit good hit) := by
  unfold hitProb prob
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun w hw => ?_
  have h0 := D.weight_nonneg w hw
  cases hw' : good w
  · simp only [hw', Bool.not_false, bit,
      ite_true, mul_one]
    have hh : score books (gateHit good hit) w = 0 := by
      unfold score gateHit
      simp [hw', bit]
    rw [hh]
    simp only [lt_self_iff_false, ite_false, add_zero]
    split
    · exact le_rfl
    · exact h0
  · have hh : score books (gateHit good hit) w = score books hit w := by
      simp [score, gateHit, hw']
    rw [hh]
    simp [hw', bit]

theorem gated_hitProb_le {W B : Type*} (D : OutcomeLaw W) (books : Finset B)
    (good : W → Bool) (hit : W → B → Bool) :
    hitProb D books (gateHit good hit) ≤ hitProb D books hit := by
  unfold hitProb
  refine Finset.sum_le_sum fun w hw => ?_
  have h0 := D.weight_nonneg w hw
  cases hw' : good w
  · have hh : score books (gateHit good hit) w = 0 := by
      simp [score, gateHit, hw', bit]
    rw [hh]
    simp only [lt_self_iff_false, ite_false]
    split
    · exact h0
    · exact le_rfl
  · have hh : score books (gateHit good hit) w = score books hit w := by
      simp [score, gateHit, hw']
    rw [hh]

/-- Upper threshold at a fixed coefficient c>2. The input bounds only
the good-prefix event; the bad prefix probability is charged just once. -/
theorem upper_threshold_of_relative_survival
    {W : ℕ → Type*} {V : ℕ → Type} [∀ n, DecidableEq (V n)]
    {c lambda0 : ℝ} (hc : 2 < c) (hl : 0 < lambda0)
    (D : ∀ n, OutcomeLaw (W n)) (U : ∀ n, Finset (V n))
    (hCard : ∀ n, (U n).card = n)
    (good : ∀ n, W n → Bool) (hit : ∀ n, W n → Book (V n) → Bool)
    (p err : ℕ → ℝ) (hCal : ∀ᶠ n in atTop, (p n)^2 = lambda0/n)
    (hRate : Tendsto err atTop (𝓝 0))
    (hBad : Tendsto (fun n => prob (D n) (fun w => !good n w)) atTop (𝓝 0))
    (hUpper : ∀ᶠ n in atTop, ∀ b ∈ allSecondBooks (U n) (tipCount c n),
      prob (D n) (fun w => good n w && hit n w b) ≤ (1+err n)*(p n)^(2*tipCount c n)) :
    Tendsto (fun n => hitProb (D n) (allSecondBooks (U n) (tipCount c n)) (hit n))
      atTop (𝓝 0) := by
  let K := tipCount c
  let mu := bookMass lambda0 K
  let exactMu := exactBookMass lambda0 K
  have hr : Tendsto (fun n => exactMu n/mu n) atTop (𝓝 1) :=
    exactBookMass_relative (by linarith) hl
  have h0 : Tendsto exactMu atTop (𝓝 0) := by
    have ht := hr.mul (bookMass_tendsto_zero hc hl)
    rw [one_mul] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact div_mul_cancel₀ _ (bookMass_positive hl hn K).ne'
  let bad : ℕ → ℝ := fun n => prob (D n) (fun w => !good n w)
  have hRight : Tendsto (fun n => bad n + (1+err n)*exactMu n) atTop (𝓝 0) := by
    simpa [bad] using hBad.add ((hRate.const_add (1 : ℝ)).mul h0)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hRight
  · exact Filter.Eventually.of_forall fun n => (hitProb_mem_Icc (D n) _ _).1
  · filter_upwards [hCal, hUpper] with n hp hu
    have hi := hitProb_le_gated_plus_bad (D n) (allSecondBooks (U n) (K n)) (good n) (hit n)
    have hf := first_mass_upper (D n) (U n) (K n) (gateHit (good n) (hit n)) hu
    rw [hCard, mass_eq_exact_bookMass K hp] at hf
    exact hi.trans (add_le_add_right
      ((hitProb_le_first (D n) (allSecondBooks (U n) (K n)) (gateHit (good n) (hit n))).trans hf) _)

end

end JSP960.CodegreeMomentAssembly

namespace JSP960.CodegreeMomentAssembly

noncomputable section
open scoped BigOperators

/-- Presence of every anchor-to-tip edge. The process can supply the
terminal adjacency predicate as this query's input. -/
def bookPresent {V : Type} (edge : V → V → Prop) (b : Book V) : Bool := by
  classical
  exact decide (∀ x ∈ b.1, ∀ y ∈ b.2, edge x y)

def commonNeighbors {V : Type} [DecidableEq V] (U A : Finset V)
    (edge : V → V → Prop) : Finset V := by
  classical
  exact U.filter (fun y => y ∉ A ∧ ∀ x ∈ A, edge x y)

/-- The positive book-count event is exactly the maximum common-neighbor
threshold: there is an unordered anchor pair with at least k common
neighbors. No graph randomness is used in this identification. -/
theorem book_hit_iff_codegree_threshold {V : Type} [DecidableEq V]
    (U : Finset V) (k : ℕ) (edge : V → V → Prop) :
    (∃ b ∈ allSecondBooks U k, bookPresent edge b = true) ↔
      ∃ A ∈ U.powersetCard 2, k ≤ (commonNeighbors U A edge).card := by
  classical
  constructor
  · rintro ⟨b,hb,hp⟩
    have hbp := mem_books.mp hb
    have hEdge : ∀ x ∈ b.1, ∀ y ∈ b.2, edge x y := by simpa [bookPresent] using hp
    have hSub : b.2 ⊆ commonNeighbors U b.1 edge := by
      intro y hy
      have hmem := Finset.mem_sdiff.mp (hbp.2.1 hy)
      exact Finset.mem_filter.mpr ⟨hmem.1,hmem.2,fun x hx => hEdge x hx y hy⟩
    refine ⟨b.1, Finset.mem_powersetCard.mpr hbp.1, ?_⟩
    rw [← hbp.2.2]
    exact Finset.card_le_card hSub
  · rintro ⟨A,hA,hk⟩
    obtain ⟨S,hS,hK⟩ := Finset.exists_subset_card_eq hk
    let b : Book V := ⟨A,S⟩
    have hSU : S ⊆ U \ A := by
      intro y hy
      have hm := Finset.mem_filter.mp (hS hy)
      exact Finset.mem_sdiff.mpr ⟨hm.1,hm.2.1⟩
    have hB : b ∈ allSecondBooks U k :=
      mem_books.mpr ⟨Finset.mem_powersetCard.mp hA,hSU,hK⟩
    refine ⟨b,hB,?_⟩
    have hE : ∀ x ∈ b.1, ∀ y ∈ b.2, edge x y := fun x hx y hy =>
      (Finset.mem_filter.mp (hS hy)).2.2 x hx
    simpa [bookPresent] using hE

theorem score_pos_iff_exists_book {W B : Type*} (books : Finset B)
    (hit : W → B → Bool) (w : W) :
    0 < score books hit w ↔ ∃ b ∈ books, hit w b = true := by
  constructor
  · intro h
    by_contra! hf
    have h0 : score books hit w = 0 := Finset.sum_eq_zero fun b hb => by simp [bit,hf b hb]
    linarith
  · rintro ⟨b,hb,hTrue⟩
    have h1 : bit (hit w b) ≤ score books hit w :=
      Finset.single_le_sum (fun x _ => bit_nonneg (hit w x)) hb
    simp [bit,hTrue] at h1
    linarith

/-- Finite-law probability of the graph's codegree threshold, with no
extra conditioning or replacement of the graph-valued experiment. -/
theorem hitProb_eq_graph_threshold {W : Type*} {V : Type} [DecidableEq V]
    (D : OutcomeLaw W) (U : Finset V) (k : ℕ) (edge : W → V → V → Prop) :
    hitProb D (allSecondBooks U k) (fun w => bookPresent (edge w)) =
      ∑ w ∈ D.outcomes,
        if ∃ A ∈ U.powersetCard 2, k ≤ (commonNeighbors U A (edge w)).card
        then D.weight w else 0 := by
  classical
  unfold hitProb
  exact Finset.sum_congr rfl fun w _ => by
    have hEq := (score_pos_iff_exists_book (allSecondBooks U k) (fun z => bookPresent (edge z)) w).trans
      (book_hit_iff_codegree_threshold U k (edge w))
    by_cases hp : 0 < score (allSecondBooks U k) (fun z => bookPresent (edge z)) w
    · rw [ite_eq_left hp, ite_eq_left (hEq.mp hp)]
    · rw [ite_eq_right hp, ite_eq_right (fun hh => hp (hEq.mpr hh))]

end

end JSP960.CodegreeMomentAssembly
