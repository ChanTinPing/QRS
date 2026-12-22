module

public import CriticalQueryTrueFIFOTranscript
public import CriticalQueryRareNearFar
public import CriticalQueryActiveBirthWindow
@[expose] public section

/-!
# Local active clipping charge written around its actual hidden center
For an old discarded common neighbor, pair each live endpoint with one
processed endpoint that witnessed its old exposure. A fresh multiply
tagged center pays one pair of live endpoints. A previously forced root
appearing as a common neighbor was already processed, except possibly
the current parent, which cannot be its own neighbor.
-/
namespace JSP960.CriticalQuery.FixedSample
open Finset FIFO
noncomputable section
variable {V : Type*} [DecidableEq V]

def pendingRoot (T : LiveState V) : Prop :=
  ∀ w∈T.roots,w∈T.processed ∨ active T.queue=[w]

theorem TrueBFSStep.pendingRoot (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    {T F : LiveState V} {o : Observation V} (hs : TrueBFSStep G S T o F)
    (h : pendingRoot T) : pendingRoot F := by
  cases hs with
  | pop x old ho born hn hb =>
    intro w hw
    apply Or.inl
    rcases h w hw with hD | hQ
    · exact mem_insert_of_mem hD
    · have he : active T.queue=x::(old++T.queue.next) := by simp [active,ho]
      rw [he] at hQ
      exact mem_insert.mpr (Or.inl (List.cons.inj hQ).1.symm)
  | restart x hE hx hd =>
    intro w hw
    rcases mem_insert.mp hw with rfl | hw
    · exact Or.inr (fifo_exact_restart T.queue.generation w)
    · rcases h w hw with hD | hQ
      · exact Or.inl hD
      · rw [hE] at hQ
        cases hQ

theorem TrueBFSRun.pendingRoot (G : SimpleGraph V) [DecidableRel G.Adj] (P S : Finset V)
    {F : LiveState V} {ys : List (Observation V)} (h : TrueBFSRun G S (initialState P) ys F) :
    pendingRoot F := by
  have hp (T F : LiveState V) (ys : List (Observation V)) (h : TrueBFSRun G S T ys F) :
      FixedSample.pendingRoot T→FixedSample.pendingRoot F := by
    induction h with
    | nil => exact id
    | cons T U F y ys hy hs ih => exact fun ht => ih (hy.pendingRoot G S ht)
  exact hp _ _ _ h (by simp [FixedSample.pendingRoot,initialState])

omit [DecidableEq V] in
theorem forced_center_already_processed (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : LiveState V) (hT : pendingRoot T) (x w : V) (old : List V)
    (hx : T.queue.current=x::old) (hw : w∈T.roots) (ha : G.Adj x w) :
    w∈T.processed := by
  rcases hT w hw with hd | hh
  · exact hd
  · have he : active T.queue=x::(old++T.queue.next) := by simp [active,hx]
    rw [he] at hh
    exact (G.ne_of_adj ha (List.cons.inj hh).1).elim

theorem active_raw_overcount_near_center_form (G : SimpleGraph V) [DecidableRel G.Adj]
    (P D R L : Finset V) (x : V) :
    let C := hostHits G x P
    let F := hostHits G x (actualUnseen G P D R)
    (∑ w∈C,hitsNat G L w)-(F.filter (fun w=>1≤hitsNat G L w)).card ≤
      ∑ w∈C, ((if w∈R then hitsNat G L w else 0)+
        hitsNat G L w*hitsNat G D w+(hitsNat G L w).choose 2) := by
  dsimp only
  let C := hostHits G x P
  let F := hostHits G x (actualUnseen G P D R)
  have hFC : F⊆C := filter_subset_filter _ sdiff_subset
  have hA := true_rare_near_far G C F ∅ L hFC (by simp)
  simp only [empty_union,hitsNat,hostHits,filter_empty,card_empty,sum_const_zero,zero_add] at hA
  change (∑ w∈C,hitsNat G L w)-(F.filter (fun w=>1≤hitsNat G L w)).card ≤
    (∑ w∈C\F,hitsNat G L w)+∑ w∈F,(hitsNat G L w).choose 2 at hA
  apply hA.trans
  rw [sum_add_distrib]
  apply add_le_add
  · have hs : C\F=C.filter (fun w=>w∉F) := by ext w; simp
    rw [hs,sum_filter]
    apply sum_le_sum
    intro w hw
    change w∈P.filter (G.Adj x) at hw
    rw [mem_filter] at hw
    by_cases hf : w∈F
    · simp [hf]
    · have hm : w∈R ∨ w∈neighborUnion G P D := by
        by_contra! hn
        exact hf (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hw.1,fun h => (mem_union.mp h).elim hn.1 hn.2⟩,hw.2⟩)
      rw [ite_eq_left hf]
      rcases hm with hr | hD'
      · simp [hr]
      · obtain ⟨y,hy,hY⟩ := mem_biUnion.mp hD'
        have hwY : G.Adj y w := (mem_filter.mp hY).2
        have hpos : 1≤hitsNat G D w := one_le_card.mpr ⟨y,mem_filter.mpr ⟨hy,hwY.symm⟩⟩
        exact (Nat.le_mul_of_pos_right _ (by omega : 0 < hitsNat G D w)).trans (Nat.le_add_left _ _)
  · exact sum_le_sum_of_subset_of_nonneg hFC (fun _ _ _ => Nat.zero_le _)

#print axioms TrueBFSRun.pendingRoot
#print axioms active_raw_overcount_near_center_form
end
end JSP960.CriticalQuery.FixedSample
