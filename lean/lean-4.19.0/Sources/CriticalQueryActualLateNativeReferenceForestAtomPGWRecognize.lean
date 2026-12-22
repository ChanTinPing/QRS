module

public import CriticalQueryActualLateNativeCyclicPGWCyclicRanks
public import CriticalQueryActualLateNativeReferenceForestAtomPGWRingCount
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable SimpleGraph
open scoped Classical
noncomputable section

open scoped Fin.NatCast in
theorem native_pgw_fin_successor_closed (m : ℕ) [NeZero m]
    (P : Fin m→Prop) (a : Fin m) (ha : P a) (h : ∀ i,P i→P (i+1)) :
    ∀ i,P i := by
  have hp : ∀ j : ℕ,P (a+(j:Fin m)) := by
    intro j
    induction j with
    | zero => simpa using ha
    | succ j ih => simpa [Nat.cast_succ,add_assoc] using h (a+(j:Fin m)) ih
  intro i
  obtain ⟨j,hj⟩ : ∃ j : ℕ,(j:Fin m)=i-a := ⟨(i-a).val,by apply Fin.ext; rw [Fin.val_natCast,Nat.mod_eq_of_lt (i-a).isLt]⟩
  specialize hp j
  rw [hj,add_comm a,sub_add_cancel] at hp
  exact hp

theorem native_pgw_seed_ring_neighbours (o m : ℕ) (hm : 3≤m) (i j : Fin (m+1)) :
    (o+i.val,o+j.val)∈nativePGWRingBlock o (m+1) ↔ j=i+1∨j=i-1 := by
  have hW := native_pgw_ring_pairs_well_formed o (m+1) (by omega)
  constructor
  · intro h
    obtain ⟨b,hb,h|h⟩ := (native_pgw_ring_block_mem _ _ _ _).mp h
    · left
      have hp : b=i.val := by omega
      subst b
      apply Fin.ext
      rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (show 1<m+1 by omega)]
      omega
    · right
      have hp : b=j.val := by omega
      subst b
      have hh : i=j+1 := by
        apply Fin.ext
        rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (show 1<m+1 by omega)]
        omega
      rw [hh,add_sub_cancel_right]
  · rintro (rfl|rfl)
    · apply (native_pgw_ring_block_mem _ _ _ _).mpr
      refine ⟨i.val,i.isLt,Or.inl ⟨rfl,?_⟩⟩
      rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (show 1<m+1 by omega)]
    · have hr : (o+(i-1).val,o+i.val)∈nativePGWRingBlock o (m+1) := by
        apply (native_pgw_ring_block_mem _ _ _ _).mpr
        refine ⟨(i-1).val,(i-1).isLt,Or.inl ⟨rfl,?_⟩⟩
        have hh : i=(i-1)+1 := (sub_add_cancel i 1).symm
        conv_lhs => rw [hh,Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (show 1<m+1 by omega)]
      exact (hW _ _ hr).2

theorem native_pgw_seed_edges_do_not_cross_block (o : ℕ) (ls : List ℕ) (pre : List ℕ)
    (l : ℕ) (post : List ℕ) (he : ls=pre++l::post) (x y : ℕ)
    (hx : o+pre.sum≤x ∧ x<o+pre.sum+l)
    (h : (x,y)∈nativeCyclicCanonicalSeedPairs o ls) :
    o+pre.sum≤y ∧ y<o+pre.sum+l := by
  subst ls
  induction pre generalizing o with
  | nil =>
    simp only [List.sum_nil,Nat.add_zero] at hx ⊢
    change (x,y)∈nativePGWRingBlock o l∪nativeCyclicCanonicalSeedPairs (o+l) post at h
    rcases mem_union.mp h with h|h
    · exact (native_pgw_ring_endpoints o l x y h).2.2
    · have hh := (native_pgw_seed_bounds (o+l) post x y h).1
      omega
  | cons j p ih =>
    simp only [List.cons_append,List.sum_cons] at hx h ⊢
    change (x,y)∈nativePGWRingBlock o j∪nativeCyclicCanonicalSeedPairs (o+j) (p++l::post) at h
    rcases mem_union.mp h with h|h
    · have hh := (native_pgw_ring_endpoints o j x y h).2.1
      omega
    · have hh := ih (o+j) (by omega) h
      omega

theorem native_pgw_seed_cycle_is_one_block (o : ℕ) (ls : List ℕ) (m : ℕ)
    (e : Fin (m+2)↪ℕ) (hE : ∀ i,(e i,e (i+1))∈nativeCyclicCanonicalSeedPairs o ls) :
    ∃ pre l post, ls=pre++l::post ∧
      ∀ i,o+pre.sum≤e i ∧ e i<o+pre.sum+l := by
  have h0 := native_pgw_seed_bounds o ls (e 0) (e (0+1)) (hE 0)
  obtain ⟨p,l,q,hL,h1,h2⟩ := native_pgw_seed_list_block ls (e 0-o) (by omega)
  refine ⟨p,l,q,hL,native_pgw_fin_successor_closed _ _ 0 (by omega) ?_⟩
  intro i hi
  exact native_pgw_seed_edges_do_not_cross_block o ls p l q hL _ _ hi (hE i)

#print axioms native_pgw_seed_cycle_is_one_block
end
end JSP960.CriticalQuery.FixedSample
