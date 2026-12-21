module

public import Response.Cube.Legal
@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Response.Cube.Sequential

variable {d : ℕ} {x y z w : Vertex d} {i j k l : Fin d} {s : Finset (Edge d)}

/-- Adjacency in a spanning subgraph of the ordinary Boolean cube. -/
def adjacent (s : Finset (Edge d)) (x y : Vertex d) :=
  ∃ i, y = flip x i ∧ side x i ∈ s

def noFourCycle (s : Finset (Edge d)) :=
  ∀ x y z w, [x,y,z,w].Nodup →
    adjacent s x y → adjacent s y z → adjacent s z w → ¬adjacent s w x

theorem twice (x : Vertex d) (i : Fin d) : flip (flip x i) i = x := by
  simp [flip,Function.update_idem,Function.update_eq_self]

theorem moved (x : Vertex d) (i : Fin d) : x ≠ flip x i := by
  intro h
  have bad : x i = !(x i) := by simpa [flip] using congrFun h i
  cases hx : x i <;> simp [hx] at bad

theorem adjacent.symm (h : adjacent s x y) : adjacent s y x := by
  obtain ⟨i,rfl,mem⟩ := h
  exact ⟨i,(twice x i).symm,by simpa [side,flip,Function.update_idem] using mem⟩

theorem different (x : Vertex d) (ne : i ≠ j) : flip x i ≠ flip x j := by
  intro h
  have bad : !(x i) = x i := by simpa [flip,ne] using congrFun h i
  cases hx : x i <;> simp [hx] at bad

theorem across (x : Vertex d) (ne : i ≠ j) : x ≠ flip (flip x i) j := by
  intro h
  have bad : x i = !(x i) := by simpa [flip,ne] using congrFun h i
  cases hx : x i <;> simp [hx] at bad

theorem commute (x : Vertex d) (ne : i ≠ j) : flip (flip x i) j = flip (flip x j) i := by
  funext b
  by_cases hi : b = i
  · subst b; simp [flip,ne]
  by_cases hj : b = j
  · subst b; simp [flip,ne.symm]
  simp [flip,hi,hj]

theorem opposite (ne : i ≠ j) (nd : x ≠ flip (flip x j) l)
    (eq : flip (flip x i) k = flip (flip x j) l) : k = j := by
  have jl : j ≠ l := by rintro rfl; exact nd (twice _ _).symm
  by_contra kj
  have bad : x j = !(x j) := by
    simpa [flip,ne.symm,Ne.symm kj,jl] using congrFun eq j
  cases hx : x j <;> simp [hx] at bad

theorem free_iff_no_cycle : Free s ↔ noFourCycle s := by
  constructor
  · intro h x y z w nd xy yz zw wx
    have xz : x ≠ z := fun eq => nd.notMem (by simp [eq])
    have yw : y ≠ w := fun eq => nd.of_cons.notMem (by simp [eq])
    obtain ⟨i,rfl,xi⟩ := xy
    obtain ⟨j,rfl,xj⟩ := wx.symm
    obtain ⟨k,rfl,yk⟩ := yz
    obtain ⟨l,eq,wl⟩ := zw.symm
    have ne : i ≠ j := fun e => yw (congrArg (flip x) e)
    have k' := opposite ne (eq ▸ xz) eq
    have l' := opposite ne.symm xz eq.symm
    subst k
    subst l
    exact h x i j ne xi xj yk wl
  · intro h x i j ne xi xj yj wi
    let u := flip (flip x i) j
    have uw : u ≠ flip x j := by
      dsimp [u]
      rw [commute x ne]
      exact (moved _ _).symm
    have nd : [x,flip x i,u,flip x j].Nodup := by
      simp [u,moved,across x ne,different x ne,show flip (flip x i) j ≠ flip x j from uw]
    exact h _ _ _ _ nd ⟨i,rfl,xi⟩ ⟨j,rfl,yj⟩
      (adjacent.symm ⟨i,commute x ne,wi⟩) (adjacent.symm ⟨j,rfl,xj⟩)

theorem legal_iff_no_cycle {e : Edge d} :
    e ∈ legal s ↔ e ∉ s ∧ noFourCycle (insert e s) :=
  allowed.trans (and_congr_right fun _ => free_iff_no_cycle)

end Response.Cube.Sequential
