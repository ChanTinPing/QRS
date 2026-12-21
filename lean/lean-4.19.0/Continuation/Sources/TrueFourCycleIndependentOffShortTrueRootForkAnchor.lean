module

public import TrueFourCycleIndependentOffShortSoleAliasActualFreshAbsoluteTail
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

/-- Genuine root fork, not the k=0 member with one positive shared
birth. The two terminal supports intersect only on the formal root
if the two fresh addition rosters are disjoint and outside it. -/
theorem off_short_root_fork_common_label
    (root U V E F : Finset ℕ)
    (hu : Disjoint U root) (_hv : Disjoint V root) (huv : Disjoint U V)
    (he : E⊆root∪U) (hf : F⊆root∪V) :
    E∩F⊆root := by
  intro x hx
  obtain ⟨hxE,hxF⟩ := mem_inter.mp hx
  obtain hx | hxU := mem_union.mp (he hxE)
  · exact hx
  obtain hx | hxV := mem_union.mp (hf hxF)
  · exact (Finset.disjoint_left.mp hu hxU hx).elim
  · exact (Finset.disjoint_left.mp huv hxU hxV).elim

/-- If every forward move adds a new name, a terminal label from the
initial resource is present through the entire positive word.
No positive label is silently reintroduced after dropout. -/
theorem off_short_root_fork_anchor_persists
    (k : ℕ) (S : ℕ→Finset ℕ) (born : ℕ→ℕ) (x : ℕ)
    (hstep : ∀ j<k,S (j+1)⊆insert (born j) (S j))
    (hnew : ∀ j<k,born j≠x) (hx : x∈S k) :
    ∀ j≤k,x∈S j := by
  intro j hj
  induction k with
  | zero =>
    have he : j=0 := by omega
    exact he ▸ hx
  | succ k ih =>
    by_cases he : j=k+1
    · exact he ▸ hx
    · have hj' : j≤k := by omega
      have hx' : x∈S k := by
        obtain he'|hx' := Finset.mem_insert.mp (hstep k (by omega) hx)
        · exact ((hnew k (by omega)) he'.symm).elim
        · exact hx'
      exact ih (fun l hl=>hstep l (by omega)) (fun l hl=>hnew l (by omega)) hx' hj'

end
end JSP960.TrueFourCycle
