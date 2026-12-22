module

public import CriticalQueryActualRates
public import CriticalQueryActualRareMarks
@[expose] public section

/-!
# Split the actual rare-surplus error into near pairs and genuine triples
Near pairs are paid once (not once per fresh/old cause). Only the far
endpoints enter the processed-parent triples and within-child far/far
multiplicities. Force-only roots are kept as a separate positive charge.
-/
namespace JSP960.CriticalQuery.FixedSample
open Finset
variable {V : Type*} [DecidableEq V]
noncomputable section

def hitsNat (G : SimpleGraph V) [DecidableRel G.Adj] (L : Finset V) (z : V) : ℕ :=
  (hostHits G z L).card

theorem hits_union_disjoint (G : SimpleGraph V) [DecidableRel G.Adj] (L R : Finset V) (z : V)
    (h : Disjoint L R) : hitsNat G (L∪R) z = hitsNat G L z + hitsNat G R z := by
  unfold hitsNat hostHits
  rw [filter_union,card_union_of_disjoint]
  exact h.mono (filter_subset _ _) (filter_subset _ _)

private theorem one_bitor_choose (m : ℕ) :
    m ≤ (if 1 ≤ m then 1 else 0) + m.choose 2 := by
  cases m with
  | zero => simp
  | succ n =>
    simp only [Nat.succ_le_succ_iff,Nat.zero_le,ite_true, Nat.choose_succ_succ,
      Nat.choose_one_right]
    omega

/-- Overcount from all active edges is bounded by near row incidences, old
far incidences, and new far/far triples. This is the counting step of the
rare-error estimate, before any stochastic average. -/
theorem true_rare_near_far (G : SimpleGraph V) [DecidableRel G.Adj]
    (C fresh near far : Finset V) (hF : fresh ⊆ C) (hD : Disjoint near far) :
    let raw := ∑ z ∈ C, hitsNat G (near∪far) z
    let tagged := (fresh.filter (fun z => 1≤hitsNat G (near∪far) z)).card
    raw-tagged ≤ (∑ z ∈ C, hitsNat G near z) + (∑ z ∈ C\fresh, hitsNat G far z) +
      ∑ z ∈ fresh, (hitsNat G far z).choose 2 := by
  classical
  dsimp only
  simp only [hits_union_disjoint G near far _ hD,sum_add_distrib]
  have hFt : (fresh.filter (fun z => 1≤hitsNat G far z)).card ≤
      (fresh.filter (fun z => 1≤hitsNat G near z+hitsNat G far z)).card :=
    card_le_card fun z hz => mem_filter.mpr ⟨(mem_filter.mp hz).1, by linarith [(mem_filter.mp hz).2]⟩
  have hsum := sum_le_sum (s := fresh) (fun z _ => one_bitor_choose (hitsNat G far z))
  rw [sum_add_distrib,← card_filter] at hsum
  have hsplit := sum_sdiff hF (f := hitsNat G far)
  omega

/-- A witnessed site that was read by an old processed parent pays an actual
triple intersection with that parent, current parent (by belonging to C),
and old live endpoint. Any forced-root overlap is itemized separately. -/
theorem true_old_far_triples (G : SimpleGraph V) [DecidableRel G.Adj]
    (P D R : Finset V) (x : V) (far : Finset V) :
    let C := hostHits G x P
    let F := hostHits G x (actualUnseen G P D R)
    (∑ z ∈ C\F, hitsNat G far z) ≤
      (∑ v ∈ far, ∑ w ∈ D, (hostHits G v C ∩ hostHits G w P).card) +
        ∑ z ∈ C ∩ R, hitsNat G far z := by
  classical
  let C := hostHits G x P
  let F := hostHits G x (actualUnseen G P D R)
  let A := neighborUnion G P D
  have hseen : C \ F = (C ∩ A) ∪ (C ∩ R) := by
    ext z
    simp only [C,F,A,actualUnseen,hostHits,mem_filter,mem_sdiff,mem_inter,mem_union]
    tauto
  have hsplit : ∑ z ∈ C\F, hitsNat G far z ≤
      (∑ z ∈ C∩A, hitsNat G far z) + ∑ z ∈ C∩R, hitsNat G far z := by
    rw [hseen]
    have hu : (∑ z ∈ (C∩A)∪(C∩R), hitsNat G far z) +
        (∑ z ∈ (C∩A)∩(C∩R), hitsNat G far z) =
        (∑ z ∈ C∩A, hitsNat G far z)+(∑ z ∈ C∩R, hitsNat G far z) := sum_union_inter
    omega
  apply hsplit.trans
  refine add_le_add ?_ le_rfl
  unfold hitsNat
  rw [twoStep_incidence G (C∩A) far]
  apply sum_le_sum
  intro v _
  have hh : hostHits G v (C∩A) = (hostHits G v C)∩A := by
    ext z
    simp only [hostHits,mem_filter,mem_inter]
    tauto
  have he : hostHits G v C ∩ A =
      D.biUnion (fun w => hostHits G v C ∩ hostHits G w P) := by
    ext z
    simp only [A,neighborUnion,mem_inter,mem_biUnion]
    constructor
    · exact fun ⟨h,⟨w,hw,hz⟩⟩ => ⟨w,hw,h,hz⟩
    · exact fun ⟨w,hw,h,hz⟩ => ⟨h,w,hw,hz⟩
  rw [hh,he]
  exact card_biUnion_le

#print axioms true_rare_near_far
#print axioms true_old_far_triples
end
end JSP960.CriticalQuery.FixedSample

