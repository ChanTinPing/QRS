module

public import Response.SATGraph.Inventory
@[expose] public section

/-!
# Matching every possible equal type simultaneously

Optimize the total number of matches. If a colour has an unused position on
both sides, one transposition gains a match and loses none. Apply this fact
first to variable types and then to the slots themselves. In particular we
never need to condition on agreement of the full degree histograms.
-/

open scoped Classical
open Finset Equiv Response.ER Response.Regular Response.SATModel
noncomputable section
namespace Response.SATGraph

section Exchange
variable {I A : Type} [Fintype I] [DecidableEq I] [DecidableEq A]

def coinc (v w : I → A) (u : Perm I) := univ.filter fun i => v i = w (u i)

def agree (v w : I → A) : Perm I :=
  Classical.choose (exists_max_image (univ : Finset (Perm I))
    (fun u => (coinc v w u).card) univ_nonempty)

theorem agree_max (v w : I → A) (u : Perm I) :
    (coinc v w u).card ≤ (coinc v w (agree v w)).card :=
  (Classical.choose_spec (exists_max_image (univ : Finset (Perm I))
    (fun u => (coinc v w u).card) univ_nonempty)).2 u (mem_univ u)

theorem agree_saturates (v w : I → A) (a : A) :
    (∀ i, v i = a → w (agree v w i) = a) ∨
    (∀ i, w (agree v w i) = a → v i = a) := by
  by_contra! h
  obtain ⟨⟨i,hi,hi'⟩,j,hj,hj'⟩ := h
  let u := agree v w
  let u' := (Equiv.swap i j).trans u
  have hs : coinc v w u ⊂ coinc v w u' := by
    constructor
    · intro k hk
      have he := (mem_filter.mp hk).2
      have hki : k ≠ i := by
        rintro rfl
        exact hi' (he.symm.trans hi)
      have hkj : k ≠ j := by
        rintro rfl
        exact hj' (he.trans hj)
      exact mem_filter.mpr ⟨mem_univ _,by simpa [u',swap_apply_of_ne_of_ne hki hkj]⟩
    · intro hb
      have h' : i ∈ coinc v w u' :=
        mem_filter.mpr ⟨mem_univ _,by simp [u',u,hi,hj]⟩
      exact hi' ((mem_filter.mp (hb h')).2.symm.trans hi)
  exact (agree_max v w u').not_gt (card_lt_card hs)

def common (v w : I → A) (a : A) :=
  ((coinc v w (agree v w)).filter fun i => v i = a).card

theorem common_min (v w : I → A) (a : A) :
    common v w a = min (histogram v a) (histogram w a) := by
  rw [← histogram_comp w (agree v w)]
  let u := agree v w
  let T := (coinc v w u).filter fun i => v i = a
  let L := univ.filter fun i => v i = a
  let R := univ.filter fun i => w (u i) = a
  have hl : T ⊆ L := fun i hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
  have hr : T ⊆ R := by
    intro i hi
    obtain ⟨hi,ha⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.symm.trans ha⟩
  simp only [histogram,Fintype.card_subtype]
  change T.card = min L.card R.card
  apply le_antisymm (le_min (card_le_card hl) (card_le_card hr))
  rcases agree_saturates v w a with h|h
  · refine (min_le_left _ _).trans (card_le_card ?_)
    intro i hi
    have ha := (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,ha.trans (h i ha).symm⟩,ha⟩
  · refine (min_le_right _ _).trans (card_le_card ?_)
    intro i hi
    have ha := (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(h i ha).trans ha.symm⟩,h i ha⟩

theorem matched_mass [Fintype A] (v w : I → A) :
    ∑ a, min (histogram v a) (histogram w a) = (coinc v w (agree v w)).card := by
  simp_rw [← common_min,common,Finset.card_filter]
  rw [sum_comm]
  simp

end Exchange

abbrev Shape := Bool → ℕ

def degree (a : Shape) := ∑ b, a b

variable {n m : ℕ}

def shape (v : Inventory n m) (i : Fin n) : Shape := fun b => histogram v (i,b)

def renameTo (v w : Inventory n m) := agree (shape v) (shape w)
def reorderTo (v w : Inventory n m) := agree (rename v (renameTo v w)) w

def lost (v w : Inventory n m) :=
  misses (w ∘ reorderTo v w) (rename v (renameTo v w))

theorem shape_rename (v : Inventory n m) (d : Perm (Fin n)) (i : Fin n) :
    shape (rename v d) (d i) = shape v i := by
  funext b
  simp only [shape,histogram,Fintype.card_subtype]
  congr 1
  ext j
  simp [rename,Prod.ext_iff]

/-- Any finite list of types suffices for the lower estimate. The order
and renaming work for all lists at once. -/
theorem slot_overlap (v w : Inventory n m) (T : Finset Shape) :
    lost v w + ∑ a ∈ T, degree a *
      min (histogram (shape v) a) (histogram (shape w) a) ≤ 3*m := by
  let d := renameTo v w
  let z := rename v d
  let A := coinc (shape v) (shape w) d
  have h₁ : ∑ a ∈ T, degree a * min (histogram (shape v) a) (histogram (shape w) a) ≤
      ∑ i ∈ A, degree (shape v i) := by
    simp_rw [← common_min,common,Finset.card_filter,Finset.mul_sum]
    rw [sum_comm]
    apply sum_le_sum
    intro i _
    simp [mul_ite]
    split <;> simp
  have h₂ : ∑ i ∈ A, degree (shape v i) ≤ (coinc z w (agree z w)).card := by
    rw [← matched_mass z w, Fintype.sum_prod_type, ← Equiv.sum_comp d]
    refine (sum_le_sum (g := fun i => ∑ b,
      min (histogram z (d i,b)) (histogram w (d i,b))) ?_).trans ?_
    · intro i hi
      have he : shape v i = shape w (d i) := (mem_filter.mp hi).2
      change degree (shape v i) ≤ ∑ b, min (shape (rename v d) (d i) b) (shape w (d i) b)
      simp [degree,shape_rename,he]
    · exact sum_le_sum_of_subset (subset_univ _)
  have h₃ : lost v w + (coinc z w (agree z w)).card = 3*m := by
    have c := card_filter_add_card_filter_not (s := univ) (fun i => z i = w (agree z w i))
    rw [Nat.add_comm]
    simpa [lost,misses,coinc,z,d,reorderTo,ne_comm,Ports,Nat.mul_comm] using c
  exact (Nat.add_le_add_left (h₁.trans h₂) _).trans_eq h₃

end Response.SATGraph
