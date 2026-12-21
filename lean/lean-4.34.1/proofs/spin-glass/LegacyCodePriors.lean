module

public import LegacyCodeDistance
@[expose] public section

/-! # The two priors in the original obstruction

The plain version keeps exactly M representatives. The symmetric version
contains those M representatives and all their reversals. Distinct indices
have small overlap with either choice of orientation.
-/

namespace LegacyCode
open SpinChain PriorCode ChainBoundary
noncomputable section

variable {L : ℕ}

private theorem flipped (x y : Spin L) :
    raw (ChainBoundary.flip L x) y = -raw x y := by
  unfold raw
  simp only [site, ChainBoundary.flip_sign, neg_mul, Finset.sum_neg_distrib]

private theorem flipped' (x y : Spin L) :
    raw x (ChainBoundary.flip L y) = -raw x y := by
  unfold raw
  simp only [site, ChainBoundary.flip_sign, mul_neg, Finset.sum_neg_distrib]

private theorem flip_bond (x : Spin L) (e : Edge L) :
    bond (ChainBoundary.flip L x) e = bond x e := by
  simp only [bond,ChainBoundary.flip_sign,neg_mul,mul_neg,neg_neg]

theorem flip_energy (x : Spin L) (per : Bool) (σ : ℝ) (g : Edge L → ℝ) :
    energy per σ g (flip L x) = energy per σ g x := by
  simp only [energy_expand, flip_bond]

theorem flip_flip (x : Spin L) : flip L (flip L x) = x := by
  ext i
  simp [ChainBoundary.flip]

theorem raw_self (x : Spin L) : raw x x = L := by
  have h (i : Fin L) : site (x,x) i = 1 := by
    change SpinChain.sign x i * SpinChain.sign x i = 1
    rw [← sq, ← sq_abs, abs_sign, one_pow]
  simp [raw,h]

namespace Design

variable (D : Design L)

theorem word_inj : Function.Injective D.word := by
  intro i j he
  by_contra h
  have ht := (D.both h).1
  rw [he, raw_self, abs_of_nonneg (Nat.cast_nonneg _)] at ht
  linarith [Nat.cast_nonneg (α := ℝ) L]

theorem no_flip (i j : Index L) : D.word i ≠ flip L (D.word j) := by
  intro he
  by_cases h : i = j
  · subst j
    have ht := congrArg (fun y => raw y (D.word i)) he
    simp only [flipped,raw_self] at ht
    linarith [show (128:ℝ) ≤ L by exact_mod_cast D.large]
  · have ht := (D.both h).1
    rw [he, flipped, raw_self, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)] at ht
    linarith [Nat.cast_nonneg (α := ℝ) L]

def pool := Finset.univ.image D.word

def support (rev : Bool) := if rev then D.pool ∪ D.pool.image (flip L) else D.pool

def weight (rev : Bool) (x : Spin L) : ℝ := if x ∈ D.support rev then 1 else 0

theorem pool_mem {x : Spin L} : x ∈ D.pool ↔ ∃ i, x = D.word i := by
  simp [pool,eq_comm]

theorem mem {rev : Bool} {x : Spin L} :
    x ∈ D.support rev ↔ ∃ i, x = D.word i ∨ rev = true ∧ x = flip L (D.word i) := by
  cases rev
  · simp [support,pool_mem]
  · simp only [support,ite_true,Finset.mem_union,Finset.mem_image,pool_mem,true_and]
    constructor
    · rintro (⟨i,rfl⟩|⟨y,⟨i,rfl⟩,rfl⟩)
      · exact ⟨i,Or.inl rfl⟩
      · exact ⟨i,Or.inr rfl⟩
    · rintro ⟨i,rfl|rfl⟩
      · exact Or.inl ⟨i,rfl⟩
      · exact Or.inr ⟨D.word i,⟨i,rfl⟩,rfl⟩

theorem card (rev : Bool) : (D.support rev).card = (if rev then 2 else 1) * count L := by
  have hp : D.pool.card = count L := by
    rw [pool,Finset.card_image_of_injective _ D.word_inj,Finset.card_univ]
    exact Fintype.card_fin _
  have hd : Disjoint D.pool (D.pool.image (flip L)) := by
    apply Finset.disjoint_left.mpr
    intro x hx h
    obtain ⟨i,rfl⟩ := D.pool_mem.mp hx
    obtain ⟨y,hy,he⟩ := Finset.mem_image.mp h
    obtain ⟨j,rfl⟩ := D.pool_mem.mp hy
    exact D.no_flip _ _ he.symm
  have hf : Function.Injective (flip L) := Function.LeftInverse.injective (flip_flip (L := L))
  cases rev <;> simp [support,Finset.card_union_of_disjoint hd,
    Finset.card_image_of_injective _ hf,hp,two_mul]

theorem binary (rev : Bool) (x : Spin L) :
    D.weight rev x = 0 ∨ D.weight rev x = 1 := by unfold weight; split <;> simp

theorem one (rev : Bool) (i : Index L) : D.weight rev (D.word i) = 1 :=
  ite_eq_left (D.mem.mpr ⟨i,Or.inl rfl⟩)

theorem reversed (x : Spin L) : D.weight true (flip L x) = D.weight true x := by
  have he (y : Spin L) : flip L x = y ↔ x = flip L y :=
    ⟨fun h => by rw [←h,flip_flip],fun h => by rw [h,flip_flip]⟩
  simp only [weight,D.mem,he,flip_flip,true_and,or_comm]

theorem plain (i : Index L) : D.weight false (flip L (D.word i)) = 0 := by
  apply ite_eq_right
  intro h
  obtain ⟨j,hj|⟨h',_⟩⟩ := D.mem.mp h
  · exact D.no_flip j i hj.symm
  · contradiction

theorem nonneg (rev : Bool) (x : Spin L) : 0 ≤ D.weight rev x := by
  unfold weight
  split <;> norm_num

theorem total (rev : Bool) : ∑ x, D.weight rev x ≠ 0 := by
  have h := D.one rev (D.pick (fun _ => false))
  exact ne_of_gt (lt_of_lt_of_le (zero_lt_one.trans_eq h.symm)
    (Finset.single_le_sum (fun x _ => D.nonneg rev x) (Finset.mem_univ _)))

theorem total_eq (rev : Bool) :
    ∑ x, D.weight rev x = (if rev then (2:ℝ) else 1) * count L := by
  unfold weight
  rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,D.card]
  cases rev <;> simp

theorem good (rev : Bool) : Good (D.weight rev) := by
  have hh {x : Spin L} (h : D.weight rev x ≠ 0) :
      ∃ i, x = D.word i ∨ x = flip L (D.word i) := by
    obtain ⟨i,hi⟩ := D.mem.mp (show x ∈ D.support rev by
      by_contra hn; exact h (ite_eq_right hn))
    exact ⟨i,hi.imp_right And.right⟩
  intro s t hs ht
  obtain ⟨i,hi⟩ := hh hs
  obtain ⟨j,hj⟩ := hh ht
  by_cases h : i = j
  · subst j
    right
    intro e
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> simp only [flip_bond]
  · left
    have hp := D.overlap_lt h
    rw [overlap_eq,abs_div] at hp
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;>
      simpa only [overlap_eq,abs_div,flipped,flipped',abs_neg] using hp

end Design
end
end LegacyCode
