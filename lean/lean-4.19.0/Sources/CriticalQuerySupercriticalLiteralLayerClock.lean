module

public import CriticalQuerySupercriticalLiteralLayer
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Reference
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem native_seeded_processed_mono
    (R : Finset V) (roots : List V) (hRoots : roots.toFinset⊆R) (hND : roots.Nodup)
    (g : RefFIFOState V→Prop) (x : Finset V→Bool) :
    Monotone (fun i=>(seededReferenceState R roots g x i).processed) := by
  apply monotone_nat_of_le_succ
  intro i
  let s := seededReferenceState R roots g x i
  by_cases h : g s ∧ s.queue≠[]
  · obtain ⟨v,Q,hQ⟩ := List.exists_cons_of_ne_nil h.2
    have hrow := native_seeded_one_literal_row R roots hRoots hND g x i v Q hQ h.1
    rw [hrow]
    exact fun _ hv=>mem_insert_of_mem hv
  · rw [seededReferenceState_next]
    change s.processed≤((seededReferenceFIFO R).run x (seededReferenceAdvance R g s) s).processed
    have h0 : seededReferenceAdvance R g s=0 := ite_eq_right h
    rw [h0]
    exact le_rfl

omit [Fintype V] in
theorem native_seeded_found_mono
    (R : Finset V) (roots : List V) (g : RefFIFOState V→Prop) (x : Finset V→Bool) :
    Monotone (fun i=>(seededReferenceState R roots g x i).found) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [seededReferenceState_next]
  exact (seededReferenceFIFO R).discovered_mono x _ _

theorem native_seeded_layer_clock_card
    (R : Finset V) (roots : List V) (hRoots : roots.toFinset⊆R) (hND : roots.Nodup)
    (x : Finset V→Bool) (d : ℕ) :
    (seededReferenceState R roots (fun _=>True) x (nativeSeededLayerTime R roots x d)).processed.card
      =nativeSeededLayerTime R roots x d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    let i := nativeSeededLayerTime R roots x d
    let s := seededReferenceState R roots (fun _=>True) x i
    have hs := seededReferenceState_clean R roots hRoots hND (fun _=>True) x i
    have hh := (native_seeded_layer_batch R roots hRoots hND x i s.queue [] (by simp [s])).2
    change s.processed.card=i at ih
    change (seededReferenceState R roots (fun _=>True) x (i+s.queue.length)).processed.card
      =i+s.queue.length
    rw [hh,card_union_of_disjoint hs.disjoint,ih,List.toFinset_card_of_nodup hs.nodup]

theorem native_seeded_layer_clock_ball_card
    (R : Finset V) (roots : List V) (hRoots : roots.toFinset⊆R) (hND : roots.Nodup)
    (x : Finset V→Bool) (d : ℕ) :
    nativeSeededLayerTime R roots x (d+1)=(nativePeelBall (referenceRosterGraph R x) d roots.toFinset).card := by
  rw [←native_seeded_layer_clock_card R roots hRoots hND x (d+1)]
  exact congrArg Finset.card (native_seeded_layers_exact R roots hRoots hND x d).2

theorem native_seeded_small_ball_processed
    (R : Finset V) (roots : List V) (hRoots : roots.toFinset⊆R) (hND : roots.Nodup)
    (x : Finset V→Bool) (d H : ℕ)
    (hH : (nativePeelBall (referenceRosterGraph R x) d roots.toFinset).card≤H) :
    nativePeelBall (referenceRosterGraph R x) d roots.toFinset⊆
      (seededReferenceState R roots (fun _=>True) x H).processed := by
  rw [←(native_seeded_layers_exact R roots hRoots hND x d).2]
  exact native_seeded_processed_mono R roots hRoots hND (fun _=>True) x
    ((native_seeded_layer_clock_ball_card R roots hRoots hND x d).trans_le hH)

#print axioms native_seeded_small_ball_processed
end
end JSP960.CriticalQuery.FixedSample

