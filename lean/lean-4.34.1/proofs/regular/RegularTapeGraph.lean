module

public import RegularShort
public import Response.Regular.TapeSignals
public import Response.Regular.TwinLaw
@[expose] public section

/-! Recover the directed warnings and vertex lists on the underlying
simple graph from a viable socket tape. -/
open Filter Real Finset
open scoped Classical Topology
noncomputable section
namespace Response.Regular.PairingLimit

open Response.ER.Warning SimpleGraph

variable {n d k : ℕ} {G : SimpleGraph (Fin n)} {f : socket n (d+1) → socket n (d+1)}
    (x : StarTape (Fin n) (Fin k) (d+1))

def agrees (f : socket n (d+1) → socket n (d+1)) :=
  ∀ s, outTape x (f s) = x s.1 s.2

theorem tape_warnings (hg : realizes G f) (ok : viable x) (pair : agrees x f) :
    ∃ M : Fin n → Fin n → Option (Fin k), Valid G M ∧
      ∀ v c, c ∈ available G M v ↔ c ∈ Twin.menu (x v) := by
  let M (v w : Fin n) : Option (Fin k) :=
    if h : G.Adj w v then x w ((hg.2.2 w v).mp h).choose else none
  let dst (v : Fin n) (i : Fin (d+1)) := (f (v,i)).1
  have adj (v i) : G.Adj v (dst v i) := (hg.2.2 _ _).mpr ⟨i,rfl⟩
  have inc (v i) : M (dst v i) v = x v i := by
    unfold M
    rw [dite_eq_left (adj v i)]
    exact congrArg (x v) (hg.2.1 v ((hg.2.2 v _).mp (adj v i)).choose_spec)
  have out (v i) : M v (dst v i) = outTape x (v,i) := by
    have e := inc (f (v,i)).1 (f (v,i)).2
    unfold dst at e
    rw [Prod.mk.eta,hg.1] at e
    exact e.trans (by simpa only [hg.1 _] using (pair (f (v,i))).symm)
  have menu (v c) : c ∈ available G M v ↔ c ∈ Twin.menu (x v) := by
    simp only [Twin.menu,mem_filter,mem_univ,true_and]
    constructor
    · intro h i
      rw [← inc]
      exact h _ (adj v i)
    · intro h w hw
      obtain ⟨i,rfl⟩ := (hg.2.2 _ _).mp hw
      exact (inc v i).symm ▸ h i
  refine ⟨M,⟨?_,?_⟩,menu⟩
  · intro v
    obtain ⟨a,ha⟩ := (viable_iff _).mp (ok v)
    exact ⟨a,(menu v a).mpr (mem_filter.mpr ⟨mem_univ _,ha⟩)⟩
  intro v w hw c
  obtain ⟨i,rfl⟩ := (hg.2.2 _ _).mp hw
  obtain ⟨a,ha⟩ := (viable_iff _).mp (ok v)
  have live := (viable_iff (without (x v) i)).mpr ⟨a,fun j => ha (i.succAbove j)⟩
  change M v (dst v i) = some c ↔ _
  rw [out, outTape, signal_hard _ live]
  refine forall_congr' fun z => iff_congr ?_ Iff.rfl
  constructor
  · intro h u hu hne
    obtain ⟨j,rfl⟩ := (hg.2.2 _ _).mp hu
    obtain ⟨t,rfl⟩ := Fin.exists_succAbove_eq (show j ≠ i by rintro rfl; contradiction)
    change M (dst v _) v ≠ some z
    rw [inc]
    exact h t
  · intro h t
    have hx := h _ (adj v (i.succAbove t))
      ((hg.2.1 v).ne (Fin.succAbove_ne i t))
    rw [inc] at hx
    exact hx

#print axioms tape_warnings
end Response.Regular.PairingLimit
