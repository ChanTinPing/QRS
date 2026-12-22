module

public import CriticalQueryActualLateLayerFarPlan
public import CriticalQueryOrdinalLateReflection
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable
noncomputable section

def frozenOrdinalRoots (F : AbstractOrdinalFIFO) : Finset ℕ :=
  (range F.known).filter (fun x=>F.parent x=none)

theorem frozen_ordinal_roots_card {W : ℕ} (cap : ℕ) (h : List (IntegerAction W))
    (hg : ordinalCountListGood cap h) :
    (frozenOrdinalRoots (ordinalFromCounts h)).card=ordinalCountRestarts h := by
  induction h with
  | nil => simp [frozenOrdinalRoots,ordinalFromCounts,ordinalCountRestarts]
  | cons a h ih =>
    let F := ordinalFromCounts h
    have hr := ih hg.1
    cases a with
    | none =>
      have he : frozenOrdinalRoots (ordinalFromCounts (none::h))=insert F.known (frozenOrdinalRoots F) := by
        ext x
        simp only [frozenOrdinalRoots,mem_insert,mem_filter,mem_range]
        change (x<F.known+1 ∧ appendOrdinalParent F.parent F.known 1 none x=none)↔_
        by_cases hx : x<F.known
        · have hp : ¬(F.known≤x ∧ x<F.known+1) := fun hh=>Nat.not_le_of_lt hx hh.1
          rw [appendOrdinalParent,ite_eq_right hp]
          simp [hx,hx.trans (Nat.lt_succ_self _),ne_of_lt hx]
        · by_cases hX : x=F.known
          · subst x
            simp only [appendOrdinalParent,le_refl,Nat.lt_succ_self,and_self,ite_true,lt_irrefl,true_or]
          · have hO : ¬x<F.known+1 := by omega
            simp [hx,hX,hO]
      have hNew : F.known∉frozenOrdinalRoots F := by simp [frozenOrdinalRoots]
      rw [he,card_insert_of_notMem hNew]
      exact congrArg (·+1) hr
    | some k =>
      have hN : F.queue≠[] := hg.2.1
      obtain ⟨v,vs,hq⟩:=List.exists_cons_of_ne_nil hN
      have he : frozenOrdinalRoots (ordinalFromCounts (some k::h))=frozenOrdinalRoots F := by
        ext x
        simp only [frozenOrdinalRoots,mem_filter,mem_range]
        change (x<F.known+k.val ∧ appendOrdinalParent F.parent F.known k.val F.queue.head? x=none)↔_
        by_cases hx : x<F.known
        · have hA : x<F.known+k.val := hx.trans_le (Nat.le_add_right _ _)
          simp [appendOrdinalParent,Nat.not_le_of_lt hx,hx,hA]
        · by_cases hX : x<F.known+k.val
          · simp [appendOrdinalParent,Nat.le_of_not_gt hx,hX,hq,hx]
          · simp [hX,hx]
      rw [he]
      exact hr

theorem frozen_ordinal_shallow_cover {W : ℕ} (cap : ℕ) (h : List (IntegerAction W))
    (hg : ordinalCountListGood cap h) (s : ℕ) :
    ((range (ordinalFromCounts h).known).filter (fun x=>frozenBirthOrdinalDepth h x≤s)) ⊆
      (frozenOrdinalRoots (ordinalFromCounts h)).biUnion (ordinalClosedBall (ordinalFromCounts h) s) := by
  let F := ordinalFromCounts h
  let lev := frozenBirthOrdinalDepth h
  have hD := (frozen_birth_depth_correct cap h hg).1
  have hI := ordinal_from_counts_invariant h
  intro x hx
  have hxK : x<F.known := mem_range.mp (mem_filter.mp hx).1
  have hxS : lev x≤s := (mem_filter.mp hx).2
  obtain ⟨P,hP,hDP⟩:=ordinal_ancestral_chain_at_depth F lev hD (lev x) x hxK le_rfl
  have hp0 : lev (P.vertex 0)=0 := by simpa using (hDP 0).2
  have hpR : F.parent (P.vertex 0)=none := by
    have hh := hD (P.vertex 0) (hDP 0).1
    cases hp : F.parent (P.vertex 0) with
    | none => rfl
    | some u =>
      rw [hp] at hh
      have hh2 : lev (P.vertex 0)=lev u+1 := hh.2
      omega
  have hp := exact_chain_ancestor_in_closed_ball P (lev x) (Fin.last (lev x)) (by simp)
  rw [exact_ordinal_chain_anchor P,hP] at hp
  apply mem_biUnion.mpr
  refine ⟨P.vertex 0,mem_filter.mpr ⟨mem_range.mpr (hDP 0).1,hpR⟩,?_⟩
  exact ordinal_closed_ball_mono F hxS (P.vertex 0) (ordinal_closed_ball_symm F hI hxK hp)

theorem frozen_ordinal_shallow_card {W : ℕ} (cap : ℕ) (h : List (IntegerAction W))
    (hg : ordinalCountListGood cap h) (hCap : ordinalCapInvariant (ordinalFromCounts h) cap) (s : ℕ) :
    ((range (ordinalFromCounts h).known).filter (fun x=>frozenBirthOrdinalDepth h x≤s)).card≤
      ordinalCountRestarts h*(cap+2)^s := by
  classical
  let F := ordinalFromCounts h
  let R := frozenOrdinalRoots F
  calc
    _≤(R.biUnion (ordinalClosedBall F s)).card := card_le_card (frozen_ordinal_shallow_cover cap h hg s)
    _≤∑ x∈R,(ordinalClosedBall F s x).card := card_biUnion_le
    _≤∑ _x∈R,(cap+2)^s := sum_le_sum (fun x _=>ordinal_closed_ball_card F cap hCap s x)
    _=_ := by simp [R,F,frozen_ordinal_roots_card cap h hg]

#print axioms frozen_ordinal_shallow_card
end
end JSP960.CriticalQuery.FixedSample

