module

public import BookPrivateCavityTupleWalk
@[expose] public section

namespace JSP960.BookPrivateCavity
open SimpleGraph SimpleGraph.Walk
open scoped BigOperators

section Pattern
variable {r : ℕ}
abbrev Position (r : ℕ) := Fin (r+3)
abbrev Pattern (r : ℕ) := Position r → Position r

def patternSupport (p : Pattern r) : Finset (Position r) :=
  Finset.univ.image p

abbrev PatternVertex (p : Pattern r) := ↥(patternSupport p)

def patternVertex (p : Pattern r) (i : Position r) : PatternVertex p :=
  ⟨p i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩

theorem patternVertex_surjective (p : Pattern r) : Function.Surjective (patternVertex p) := by
  intro x
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp x.2
  exact ⟨i,Subtype.ext hi⟩

def patternAdjacent (p : Pattern r) (a b : PatternVertex p) : Prop :=
  ∃ i, (a=patternVertex p i ∧ b=patternVertex p (rimNext i)) ∨
       (b=patternVertex p i ∧ a=patternVertex p (rimNext i))

def patternGraph (p : Pattern r) (hl : ∀ i, p i ≠ p (rimNext i)) :
    SimpleGraph (PatternVertex p) where
  Adj := patternAdjacent p
  symm := ⟨fun _ _ ⟨i,h⟩ => ⟨i,h.symm⟩⟩
  loopless := ⟨fun _ ⟨i,h⟩ => by
    have he : patternVertex p i = patternVertex p (rimNext i) :=
      h.elim (fun h => h.1.symm.trans h.2) (fun h => h.1.symm.trans h.2)
    exact hl i (congrArg Subtype.val he)⟩

theorem patternWalk (p : Pattern r) (hl : ∀ i, p i ≠ p (rimNext i)) :
    let G := patternGraph p hl
    ∃ (z : PatternVertex p) (w : G.Walk z z), w.length = r+3 ∧
      (∀ v, v ∈ w.support) ∧ ∀ e ∈ G.edgeSet, e ∈ w.edges := by
  let G := patternGraph p hl
  classical
  let c : CycleTuple G.Adj r := ⟨patternVertex p,fun i => ⟨i,Or.inl ⟨rfl,rfl⟩⟩⟩
  let q := (splitClosedWalk G.Adj r).symm c
  let f := q.2.1
  have he : f (Fin.last (r+3)) = f 0 := q.2.2.2.2.trans q.2.2.1.symm
  let w := (tupleWalk f q.2.2.2.1).copy rfl he
  have wl : w.length = r+3 := by rw [show w = (tupleWalk f q.2.2.2.1).copy rfl he from rfl,length_copy,tupleWalk_length]
  have ws : w.support = List.ofFn f := by rw [show w = (tupleWalk f q.2.2.2.1).copy rfl he from rfl,support_copy,tupleWalk_support]
  have we : w.edges = List.ofFn (fun i : Position r => s(f i.castSucc,f i.succ)) := by
    rw [show w = (tupleWalk f q.2.2.2.1).copy rfl he from rfl,edges_copy,tupleWalk_edges]
  have hf (i : Position r) : f i.castSucc = patternVertex p i := by
    change (@Fin.snoc (r+3) (fun _ => PatternVertex p) c.1 (c.1 0)) i.castSucc = _
    rw [Fin.snoc_castSucc]
  have hf' (i : Position r) : f i.succ = patternVertex p (rimNext i) := by
    by_cases h : i.1+1 < r+3
    · rw [← hf (rimNext i)]
      congr 1
      exact Fin.ext (by simp [rimNext,h])
    · have hh : i.succ = Fin.last (r+3) := Fin.ext (by
        have := i.2
        change i.1+1 = r+3
        omega)
      rw [hh,he,rimNext,dite_eq_right h]
      exact hf 0
  refine ⟨f 0,w,wl,?_,?_⟩
  · intro v
    obtain ⟨i,hi⟩ := patternVertex_surjective p v
    rw [← hi,← hf i,ws]
    exact List.mem_ofFn.mpr ⟨i.castSucc,rfl⟩
  · apply Sym2.ind
    intro a b h
    obtain ⟨i,hi⟩ := (SimpleGraph.mem_edgeSet G).mp h
    rw [we]
    apply List.mem_ofFn.mpr
    refine ⟨i,?_⟩
    rw [hf,hf']
    rcases hi with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rfl
    · exact Sym2.eq_swap

variable {W : Type*} [Fintype W] [DecidableEq W]
variable {adj : W → W → Prop} [DecidableRel adj]

abbrev PatternClass (adj : W → W → Prop) [DecidableRel adj] (p : Pattern r) :=
  {f : CycleTuple adj r // ∀ i j, f.1 i = f.1 j ↔ p i = p j}

noncomputable def canonicalPattern (f : Position r → W) : Pattern r :=
  fun i => Function.invFun f (f i)

omit [Fintype W] [DecidableEq W] in
theorem canonicalPattern_eq (f : Position r → W) (i j : Position r) :
    f i = f j ↔ canonicalPattern f i = canonicalPattern f j := by
  constructor
  · exact congrArg (Function.invFun f)
  · intro h
    have hi (k : Position r) : f (canonicalPattern f k) = f k :=
      Function.invFun_eq ⟨k,rfl⟩
    rw [← hi i, ← hi j,h]

noncomputable def patternLabel {p : Pattern r} (c : PatternClass adj p) (a : PatternVertex p) : W :=
    c.1.1 (Function.invFun (patternVertex p) a)

omit [Fintype W] [DecidableEq W] in
theorem patternLabel_vertex {p : Pattern r} (c : PatternClass adj p) (i : Position r) :
    patternLabel c (patternVertex p i) = c.1.1 i := by
  apply (c.2 _ _).mpr
  have he := Function.invFun_eq (f:=patternVertex p) ⟨i,rfl⟩
  exact congrArg Subtype.val he

omit [Fintype W] [DecidableEq W] in
theorem patternLabel_injective {p : Pattern r} (c : PatternClass adj p) :
    Function.Injective (patternLabel c) := by
  intro a b h
  obtain ⟨i,rfl⟩ := patternVertex_surjective p a
  obtain ⟨j,rfl⟩ := patternVertex_surjective p b
  rw [patternLabel_vertex,patternLabel_vertex] at h
  exact Subtype.ext ((c.2 i j).mp h)

omit [Fintype W] [DecidableEq W] in
theorem patternLabel_unique {p : Pattern r} :
    Function.Injective (patternLabel (adj:=adj) (p:=p)) := by
  intro a b h
  apply Subtype.ext
  apply Subtype.ext
  funext i
  rw [← patternLabel_vertex a i,← patternLabel_vertex b i,h]

omit [Fintype W] [DecidableEq W] in
theorem patternLabel_adj {p : Pattern r} (hSym : Std.Symm adj)
    (c : PatternClass adj p) {a b : PatternVertex p}
    (h : patternAdjacent p a b) : adj (patternLabel c a) (patternLabel c b) := by
  obtain ⟨i,h⟩ := h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · simpa only [patternLabel_vertex] using c.1.2 i
  · simpa only [patternLabel_vertex] using hSym.symm _ _ (c.1.2 i)

omit [Fintype W] [DecidableEq W] in
theorem pattern_has_no_loop {p : Pattern r} (hLoop : Std.Irrefl adj)
    (c : PatternClass adj p) (i : Position r) : p i ≠ p (rimNext i) := by
  intro h
  have hh := (c.2 i (rimNext i)).mpr h
  exact hLoop.irrefl _ (hh ▸ c.1.2 i)

end Pattern
end JSP960.BookPrivateCavity

