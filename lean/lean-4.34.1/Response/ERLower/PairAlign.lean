module

public import Response.ERLower.PairDecode
public import Response.SATGraph.Alignment
@[expose] public section

/-! A single name permutation and single physical slot permutation keep
all attainable degree-class overlaps simultaneously. -/
open Finset Real Equiv Response.ER Response.ER.Profile Response.Regular
open scoped Classical BigOperators
noncomputable section
namespace Response.ERLower
open Response.SATGraph
variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {m : ℕ}

def pairDegree (v : PairWord V m) (i : V) := histogram v i

def pairRename (v w : PairWord V m) : Perm V := agree (pairDegree v) (pairDegree w)

def pairAlign (v w : PairWord V m) : Perm (Slots m) := agree (pairRename v w ∘ v) w

def pairLoss (v w : PairWord V m) := endpointMismatches (w ∘ pairAlign v w) (pairRename v w ∘ v)

theorem pairDegree_rename (v : PairWord V m) (d : Perm V) (i : V) :
    pairDegree (d ∘ v) (d i)=pairDegree v i := by
  simp only [pairDegree,histogram,Fintype.card_subtype]
  congr 1
  ext j
  simp

theorem pair_overlap (v w : PairWord V m) (T : Finset ℕ) :
    pairLoss v w + ∑ a ∈ T, a * min (histogram (pairDegree v) a) (histogram (pairDegree w) a) ≤ 2*m := by
  let d := pairRename v w
  let z := d ∘ v
  let A := coinc (pairDegree v) (pairDegree w) d
  have h₁ : (∑ a ∈ T, a * min (histogram (pairDegree v) a) (histogram (pairDegree w) a)) ≤
      ∑ i ∈ A,pairDegree v i := by
    simp_rw [← common_min,common,Finset.card_filter,Finset.mul_sum]
    change (∑ a ∈ T,∑ i ∈ A,a*(if pairDegree v i=a then 1 else 0))≤_
    rw [sum_comm]
    apply sum_le_sum
    intro i _
    simp [mul_ite]
    split <;> simp
  have h₂ : (∑ i ∈ A,pairDegree v i) ≤ (coinc z w (agree z w)).card := by
    rw [← matched_mass z w,← Equiv.sum_comp d]
    refine (sum_le_sum (g:=fun i => min (histogram z (d i)) (histogram w (d i))) ?_).trans ?_
    · intro i hi
      have he : pairDegree v i=pairDegree w (d i) := (mem_filter.mp hi).2
      change pairDegree v i≤min (pairDegree (d ∘ v) (d i)) (pairDegree w (d i))
      rw [pairDegree_rename,← he,min_self]
    · exact sum_le_sum_of_subset (subset_univ _)
  have h₃ : pairLoss v w+(coinc z w (agree z w)).card=2*m := by
    have c := card_filter_add_card_filter_not (s:=univ) (fun i => z i=w (agree z w i))
    rw [Nat.add_comm]
    simpa [pairLoss,endpointMismatches,coinc,z,d,pairAlign,ne_comm,Slots,Nat.mul_comm] using c
  exact (Nat.add_le_add_left (h₁.trans h₂) _).trans_eq h₃

end Response.ERLower

#print axioms Response.ERLower.pair_overlap
