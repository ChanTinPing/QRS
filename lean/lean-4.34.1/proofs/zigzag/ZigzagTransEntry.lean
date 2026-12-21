module

public import ZigzagTransPair
@[expose] public section

/-! The conditional statistic uses the actual normalized law of the
forced partition, followed by the witness screen and a pointwise cutoff.
A probability vector over entries can encode a mixture of matchings and
non-uniform placements. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition
open Residue
variable {n b k : ℕ} {Y : Finset (Label n b)} {E F : ER.Edges n}
  {X : Graph n} {w : Graph n → ℝ}

variable {G : Graph n} {K g m : ℕ} {D : ℝ}

structure Entry (G : Graph n) (b K g : ℕ) where
  T : Finset (Label n b)
  U : Finset (Label n (b+1))
  P : Finset (Block n)
  k : ℕ
  small : T ⊆ seen G b
  big : U ⊆ seen G (b+1)
  part : P ∈ parts (left T U) b k
  budget : k + T.card + U.card ≤ K
  shape : Witness.Shape P (b-1) g
  w : Graph n → ℝ
  nonneg : ∀ X, 0 ≤ w X
  mono : ∀ X Z : Graph n, X.val ⊆ Z.val → w X ≤ w Z
  norm_pos : 0 < norm (seen G b) (internal P) w
  cutoff : ℝ
  pos : 0 < cutoff

namespace Entry

def p (a : Entry G b K g) (m : ℕ) (D : ℝ) :=
  clipped (seen G b) a.P (b-1) g m D a.cutoff a.w

def loss (a : Entry G b K g) :=
  tailCost (seen G b) (internal a.P) a.w a.cutoff

def short (a d : Entry G b K g) :=
  ratio (seen G b) (internal a.P) (internal d.P) a.w d.w

def long (a d : Entry G b K g) :=
  largeCost (seen G b) (internal a.P) (internal d.P) d.w d.cutoff

def active (a : Entry G b K g) (m : ℕ) (D : ℝ) (X : Graph n) :=
  Witness.Screen (legal (seen G b)) a.P (b-1) g m D X ∧
    Disjoint X.val (internal a.P)

theorem support {a : Entry G b K g} (h : a.p m D X ≠ 0) :
    X ∈ fibre (seen G b) ∧ OnFibre G X b K ∧ a.active m D X := by
  obtain ⟨hh,hy,hp⟩ := clip_mem h
  exact ⟨mem_filter.mpr ⟨mem_univ _,hy⟩,
    ⟨a.T,a.U,a.P,a.k,a.small,a.big,a.part,a.budget,hp⟩,hh.1,hp⟩

theorem nonnegative (a : Entry G b K g) (m : ℕ) (D : ℝ) (X : Graph n) :
    0 ≤ a.p m D X := clip_nn a.nonneg

theorem first (a : Entry G b K g) (h : Witness.Geometry n (b-1) g m D) :
    1 - (8/D + a.loss) ≤ ∑ X, a.p m D X :=
  clip_first a.nonneg a.mono a.norm_pos a.pos h a.shape

theorem pair (a d : Entry G b K g) (m : ℕ) (D : ℝ) (S L : Prop)
    (h : ∀ X, a.active m D X → d.active m D X → S ∨ L) :
    (∑ X, a.p m D X * d.p m D X) ≤
      (if S then a.short d else 0) + (if L then a.long d else 0) := by
  have nn : 0 ≤ ∑ X, a.p m D X * d.p m D X :=
    sum_nonneg fun X _ => mul_nonneg (a.nonnegative m D X) (d.nonnegative m D X)
  have hs : (∑ X, a.p m D X * d.p m D X) ≤ a.short d := sparse a.nonneg d.nonneg
  have hl : (∑ X, a.p m D X * d.p m D X) ≤ a.long d := large a.nonneg a.mono d.nonneg d.pos.le
  split_ifs with s l l
  · exact hs.trans (le_add_of_nonneg_right (nn.trans hl))
  · simpa only [add_zero] using hs
  · simpa only [zero_add] using hl
  rw [sum_eq_zero,add_zero]
  intro X _
  by_contra nz
  exact (h X (support (left_ne_zero_of_mul nz)).2.2 (support (right_ne_zero_of_mul nz)).2.2).elim s l

end Entry
#print axioms Entry.pair

end Response.Zigzag.Replica.FibreRepair.Transition
end
