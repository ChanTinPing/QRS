module

public import Response.Regular.SlotDetect
@[expose] public section

open Real Finset Matrix
noncomputable section
namespace Response.Regular.Slot.Read
variable {C : Type} [Fintype C] [LinearOrder C] {v w : Labels C → ℝ} (o : C)

structure Laws (M : Matrix (Labels C) (Labels C) ℝ) (D b c : ℝ) : Prop where
  dead : ∀ v i, (M *ᵥ v) (some i,some i) = 0
  swap : ∀ v i j, i ≠ j → hard (M *ᵥ v) i j = D * hard v j i
  soft_line : ∀ v, (∀ i j, i ≠ j → hard v i j = 0) →
    ∀ i, soft (M *ᵥ v) i = D * ((∑ a, soft v a) - soft v i)
  base_line : ∀ v, (∀ i j, allowed i j → v (i,j) = v (none,j)) →
    ∀ i, base (M *ᵥ v) i = c * (∑ a, base v a) - b * base v i
  last : ∀ v, (∀ i j, allowed i j → v (i,j) = v (none,none)) →
    (M *ᵥ v) (none,none) = 0

def eigen (D b c : ℝ) : Labels C → ℝ
  | (some i,some j) => if i = j then 0 else if i < j then D else -D
  | (some i,none) => if i = o then ((Fintype.card C:ℝ)-1)*D else -D
  | (none,some i) => if i = o then (Fintype.card C:ℝ)*c-b else -b
  | (none,none) => 0

variable {M : Matrix (Labels C) (Labels C) ℝ} {D b c : ℝ} (g : Laws M D b c)

include g
theorem evolves (a : Labels C) (v : Labels C → ℝ) (h : vanish o v (level a)) :
    eval o (M *ᵥ v) a = eigen o D b c a * eval o v a := by
  rcases a with ⟨_|i,_|j⟩
  · rw [eval,eigen,g.last v (constant o h),zero_mul]
  · have e := g.base_line v (collapses o h)
    simp only [eval,eigen,e,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum]
    split <;> ring
  · have e := g.soft_line v (hard_zero o h)
    simp only [eval,eigen,e,← mul_sum,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
    split <;> ring
  · by_cases ne : i = j
    · subst j
      simp [eval,eigen,g.dead]
    simp only [eval,eigen,ne,↓reduceIte,g.swap v i j ne,g.swap v j i (Ne.symm ne)]
    split <;> ring

def flag (g : Laws M D b c) : Flag M (eigen o D b c) where
  rank := level
  readout := linear o
  detect := inject o
  next := evolves o g

end Response.Regular.Slot.Read
