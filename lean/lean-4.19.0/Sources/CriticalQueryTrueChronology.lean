module

public import CriticalQueryTrueBirthRecord
@[expose] public section

/-!
# Chronology extracted from true fixed-sample FIFO states
Time includes root insertions. Every label seen by a given time has one
birth, and the pair of live endpoints in a real pop has closely spaced
birth times. Only a deterministic width cap is used.
-/
namespace JSP960.CriticalQuery.FixedSample
open Finset FIFO
variable {V : Type*} [DecidableEq V]

structure TrueChronology (G : SimpleGraph V) [DecidableRel G.Adj] (P S : Finset V)
    (K : ℕ) where
  state : ℕ→LiveState V
  obs : ℕ→Observation V
  initial : state 0=initialState P
  transitions : ∀ i<K, TrueBFSStep G S (state i) (obs i) (state (i+1))

namespace TrueChronology
variable {G : SimpleGraph V} [DecidableRel G.Adj] {P S : Finset V} {K : ℕ}
variable (C : TrueChronology G P S K)

theorem invariant (hS : S⊆P) (i : ℕ) (hi : i≤K) : liveInvariant G S (C.state i) := by
  induction i with
  | zero => rw [C.initial]; exact initial_invariant G P S hS
  | succ i ih => exact (C.transitions i (by omega)).invariant G S (ih (by omega))

def births (i : ℕ) : Finset V := observationBirth (C.obs i)

theorem known_union (hS : S⊆P) (i : ℕ) (hi : i≤K) :
    knownRetained (C.state i)=(range i).biUnion C.births := by
  induction i with
  | zero => simp [C.initial,initialState,knownRetained,oldActive,active]
  | succ i ih =>
    have hh := (C.transitions i (by omega)).retained_birth_interface G S (C.invariant hS i (by omega))
    rw [hh.1,ih (by omega),range_add_one,biUnion_insert,union_comm]
    rfl

theorem birth_of_known (hS : S⊆P) (i : ℕ) (hi : i≤K) (x : V)
    (hx : x∈knownRetained (C.state i)) : ∃ t < i,x∈C.births t := by
  rw [C.known_union hS i hi] at hx
  obtain ⟨t,ht,hx⟩ := mem_biUnion.mp hx
  exact ⟨t,mem_range.mp ht,hx⟩

theorem births_disjoint (hS : S⊆P) (s t : ℕ) (hst : s<t) (ht : t<K) :
    Disjoint (C.births s) (C.births t) := by
  have hh := (C.transitions t ht).retained_birth_interface G S (C.invariant hS t (by omega))
  have he : C.births s⊆knownRetained (C.state t) := by
    rw [C.known_union hS t (by omega)]
    exact fun _ h => mem_biUnion.mpr ⟨s,mem_range.mpr hst,h⟩
  exact disjoint_of_subset_left he hh.2.1

noncomputable def birthList (i : ℕ) : List V :=
  if hi : i<K then Classical.choose ((C.transitions i hi).birth_layout G S) else []

theorem birthList_spec (i : ℕ) (hi : i<K) :
    (C.birthList i).toFinset=C.births i ∧
      active (C.state (i+1)).queue=(active (C.state i).queue).tail++C.birthList i := by
  have h := Classical.choose_spec ((C.transitions i hi).birth_layout G S)
  simpa only [birthList,dite_eq_left hi,births] using And.intro h.2.1 h.2.2.1

/-- Restrict the FIFO age identity to the actual finite chronology, with
no fake labels or facts required past its last processing step. -/
theorem age_exact (hS : S⊆P) (x : V) (b d : ℕ) (hK : b+d≤K)
    (ht : ∀ j,b≤j→j<b+d→x∉C.births j)
    (ha : x∈active (C.state (b+d)).queue) :
    x∈active (C.state b).queue ∧
      (active (C.state b).queue).idxOf x=(active (C.state (b+d)).queue).idxOf x+d := by
  induction d with
  | zero => simpa using ha
  | succ d ih =>
    have he := C.birthList_spec (b+d) (by omega)
    rw [Nat.add_succ,he.2] at ha
    have hN : x∉C.birthList (b+d) := by
      intro hb
      apply ht (b+d) (by omega) (by omega)
      rw [←he.1]
      exact List.mem_toFinset.mpr hb
    obtain ⟨hMem,hIdx⟩ := idxOf_step_of_old _ _ x (C.invariant hS _ (by omega)).1 ha hN
    rw [←he.2] at hIdx
    obtain ⟨hm,hi⟩ := ih (by omega) (fun j h1 h2=>ht j h1 (by omega)) hMem
    refine ⟨hm,?_⟩
    rw [hi,hIdx,Nat.add_succ]
    simp only [Nat.succ_eq_add_one,Nat.add_assoc,Nat.add_comm 1 d]

theorem true_live_age (hS : S⊆P) (x : V) (t i W : ℕ) (hi : i≤K)
    (hti : t < i) (hx : x∈C.births t) (hLive : x∈active (C.state i).queue)
    (hW : (active (C.state (t+1)).queue).length≤W) : i-t ≤ W := by
  have he : (t+1)+(i-(t+1))=i := by omega
  have hh := C.age_exact hS x (t+1) (i-(t+1)) (by omega)
    (fun j h1 h2 hj=>(disjoint_left.mp (C.births_disjoint hS t j (by omega) (by omega))) hx hj)
    (by rwa [he])
  have hb := List.idxOf_lt_length_iff.mpr hh.1
  omega

theorem true_live_pair_birth_times (hS : S⊆P) (i W : ℕ) (hi : i≤K)
    (hW : ∀ j ≤ i,(active (C.state j).queue).length≤W) (x y : V)
    (hx : x∈active (C.state i).queue) (hy : y∈active (C.state i).queue) :
    ∃ tx < i, ∃ ty < i, x∈C.births tx ∧ y∈C.births ty ∧ tx≤ty+W ∧ ty≤tx+W := by
  have hKnown (z : V) (hz : z∈active (C.state i).queue) :
      z∈knownRetained (C.state i) := mem_union_right _ (List.mem_toFinset.mpr hz)
  obtain ⟨tx,htx,hxb⟩ := C.birth_of_known hS i hi x (hKnown x hx)
  obtain ⟨ty,hty,hyb⟩ := C.birth_of_known hS i hi y (hKnown y hy)
  have hA := C.true_live_age hS x tx i W hi htx hxb hx (hW _ (by omega))
  have hB := C.true_live_age hS y ty i W hi hty hyb hy (hW _ (by omega))
  exact ⟨tx,htx,ty,hty,hxb,hyb,by omega,by omega⟩

#print axioms births_disjoint
#print axioms true_live_pair_birth_times
end TrueChronology
end JSP960.CriticalQuery.FixedSample
