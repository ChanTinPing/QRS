module

public import CriticalQueryTrueResidualForestNativeCorePlantedReach
public import CriticalQueryTrueResidualForestCyclicLongPath
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.WalkDecomp
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V]

theorem forest_shortest_root_path_no_other_seed (G : SimpleGraph V) (S K : Finset V) (z : V)
    (h : forestSeedReachable G S K z) :
    ∃ (x y : ↥S) (p : (G.induce (S:Set V)).Walk x y),
      x.val∈K ∧ y.val=z ∧ p.IsPath ∧ ∀ w∈p.support.tail,w.val∉K := by
  obtain ⟨x,y,hx,hy,hR⟩ := h
  obtain ⟨p,hp⟩ := hR.exists_isPath
  let P (m : ℕ) := ∃ (x : ↥S) (p : (G.induce (S:Set V)).Walk x y), x.val∈K ∧ p.IsPath ∧ p.length=m
  have hn : ∃ m,P m := ⟨p.length,x,p,hx,hp,rfl⟩
  obtain ⟨v,r,hv,hr,hLen⟩ := Nat.find_spec hn
  refine ⟨v,y,r,hv,hy,hr,?_⟩
  intro w hw hwK
  have hs : w∈r.support := List.mem_of_mem_tail hw
  have hNe : v≠w := by
    rintro rfl
    have hE : r.support.head?=some v := by cases r <;> rfl
    have hN := hr.support_nodup
    cases hL : r.support with
    | nil => simp [hL] at hE
    | cons a L =>
      have ha : a=v := by simpa [hL] using hE
      subst a
      exact (List.nodup_cons.mp (hL ▸ hN)).1 (by simpa [hL] using hw)
  let u := r.takeUntil w hs
  let w' := r.dropUntil w hs
  have hSplit : u.append w'=r := r.take_spec hs
  have hpath : w'.IsPath := Walk.IsPath.of_append_right (hSplit.symm ▸ hr)
  have hPos : 0<u.length := Nat.pos_of_ne_zero (fun h0=>hNe (Walk.eq_of_length_eq_zero h0))
  have hLt : w'.length<Nat.find hn := by
    have HH := congrArg Walk.length hSplit
    rw [Walk.length_append,hLen] at HH
    omega
  exact (Nat.not_lt_of_ge (Nat.find_min' hn ⟨w,w',hwK,hpath,rfl⟩)) hLt

def forestWalkTailEnd (x : V) (w : List V) : V := w.getLastD x

theorem forest_induced_walk_tail_chart (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    {x y : ↥S} (p : (G.induce (S:Set V)).Walk x y) :
    let w := p.support.tail.map Subtype.val
    w∈forestWalkTail G S x.val p.length ∧ forestWalkTailEnd x.val w=y.val := by
  induction p with
  | nil => simp [Walk.support,forestWalkTail,forestWalkTailEnd]
  | @cons u v w h p ih =>
    obtain ⟨hMem,hEnd⟩ := ih
    have he : p.support.map Subtype.val=v.val :: p.support.tail.map Subtype.val := by
      cases p <;> rfl
    simp only [Walk.length_cons,Walk.support_cons,List.tail_cons,he,forestWalkTail]
    constructor
    · exact mem_biUnion.mpr ⟨v.val,mem_filter.mpr ⟨v.property,h⟩,
        mem_image.mpr ⟨p.support.tail.map Subtype.val ,hMem,he.symm⟩⟩
    · change forestWalkTailEnd u.val (p.support.map Subtype.val)=w.val
      calc
        _ = forestWalkTailEnd u.val (v.val::p.support.tail.map Subtype.val) :=
          congrArg (forestWalkTailEnd u.val) he
        _ = forestWalkTailEnd v.val (p.support.tail.map Subtype.val) := by
          generalize p.support.tail.map Subtype.val = l
          cases l <;> rfl
        _ = _ := hEnd

theorem forest_seed_reach_has_fresh_simple_tape (G : SimpleGraph V) [DecidableRel G.Adj]
    (U K S : Finset V) (hK : K⊆U) (hS : S⊆U\K) (z : V)
    (h : forestSeedReachable G (K∪S) K z) :
    ∃ x∈K,∃ j≤U.card,∃ w∈forestWalkTail G U x j,
      (x::w).Nodup ∧ w.toFinset⊆S ∧ forestWalkTailEnd x w=z := by
  obtain ⟨x,y,p,hx,hy,hN,hF⟩ := forest_shortest_root_path_no_other_seed G _ K z h
  let w := p.support.tail.map Subtype.val
  have hSup : x.val::w=p.support.map Subtype.val := by cases p <;> rfl
  have hS' : K∪S⊆U := union_subset hK (hS.trans sdiff_subset)
  have hMono (H J : Finset V) (hJ : H⊆J) (x : V) (m : ℕ) :
      forestWalkTail G H x m⊆forestWalkTail G J x m := by
    induction m generalizing x with
    | zero => exact Subset.rfl
    | succ m ih =>
      intro l hl
      rw [forestWalkTail,mem_biUnion] at hl ⊢
      obtain ⟨a,ha,ha'⟩ := hl
      obtain ⟨b,hb,he⟩ := mem_image.mp ha'
      exact ⟨a,mem_filter.mpr ⟨hJ ((mem_filter.mp ha).1),(mem_filter.mp ha).2⟩,
        mem_image.mpr ⟨b,ih _ hb,he⟩⟩
  obtain ⟨hw,hEnd⟩ := forest_induced_walk_tail_chart G _ p
  have hMap : (x.val::w).Nodup := by rw [hSup]; exact hN.support_nodup.map Subtype.val_injective
  have hcd : (x.val::w).toFinset.card=p.length+1 := by
    rw [List.toFinset_card_of_nodup hMap,hSup,List.length_map,Walk.length_support]
  have hSU : (x.val::w).toFinset⊆U := by
    intro z hz
    rw [hSup,List.mem_toFinset,List.mem_map] at hz
    obtain ⟨c,_,rfl⟩ := hz
    exact hS' c.property
  have hLen : p.length≤U.card := by have H := card_le_card hSU; omega
  refine ⟨x.val,hx,p.length,hLen,w,hMono _ _ hS' _ _ hw,hMap,?_,hEnd.trans hy⟩
  intro z hz
  change z∈(p.support.tail.map Subtype.val).toFinset at hz
  rw [List.mem_toFinset,List.mem_map] at hz
  obtain ⟨c,hc,rfl⟩ := hz
  exact (mem_union.mp c.property).resolve_left (hF c hc)

#print axioms forest_seed_reach_has_fresh_simple_tape
#print axioms forest_shortest_root_path_no_other_seed
end
end JSP960.CriticalQuery.FixedSample
