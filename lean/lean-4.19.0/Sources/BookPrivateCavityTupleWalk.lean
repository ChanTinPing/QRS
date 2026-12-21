module

public import BookPrivateCavityConnectedExposure
@[expose] public section
namespace JSP960.BookPrivateCavity
open SimpleGraph SimpleGraph.Walk
variable {V : Type*} {G : SimpleGraph V}

def tupleWalk : {n : ℕ} → (f : Fin (n+1) → V) →
    (∀ i : Fin n, G.Adj (f i.castSucc) (f i.succ)) → G.Walk (f 0) (f (Fin.last n))
  | 0,_,_ => .nil
  | _+1,f,h => .cons (h 0) (tupleWalk (fun i => f i.succ) (fun i => h i.succ))

theorem tupleWalk_support {n : ℕ} (f : Fin (n+1) → V)
    (h : ∀ i : Fin n, G.Adj (f i.castSucc) (f i.succ)) :
    (tupleWalk f h).support = List.ofFn f := by
  induction n with
  | zero => rw [List.ofFn_succ]; simp [tupleWalk]
  | succ n ih =>
    change f 0 :: (tupleWalk (fun i : Fin (n+1) => f i.succ) (fun i => h i.succ)).support = _
    rw [List.ofFn_succ, ih]

theorem tupleWalk_edges {n : ℕ} (f : Fin (n+1) → V)
    (h : ∀ i : Fin n, G.Adj (f i.castSucc) (f i.succ)) :
    (tupleWalk f h).edges = List.ofFn (fun i : Fin n => s(f i.castSucc,f i.succ)) := by
  induction n with
  | zero => simp [tupleWalk]
  | succ n ih =>
    change s(f 0, f (Fin.succ 0)) ::
      (tupleWalk (fun i : Fin (n+1) => f i.succ) (fun i => h i.succ)).edges = _
    rw [List.ofFn_succ, ih]
    rfl

theorem tupleWalk_length {n : ℕ} (f : Fin (n+1) → V)
    (h : ∀ i : Fin n, G.Adj (f i.castSucc) (f i.succ)) :
    (tupleWalk f h).length = n := by
  rw [← length_edges,tupleWalk_edges,List.length_ofFn]

theorem cycle_anchors {a : V} {p : G.Walk a a} (hc : p.IsCycle) :
    ∃ (r : ℕ) (w : Fin (r+3) ↪ V), r+3 = p.length ∧
        ∀ i, G.Adj (w i) (w (rimNext i)) := by
  have hb := hc.three_le_length
  let r := p.length-3
  have hr : r+3 = p.length := by omega
  have hi (i : Fin (r+3)) : i.1 ∈ Set.Iio p.length := by change i.1 < p.length; omega
  let w : Fin (r+3) ↪ V := ⟨fun i => p.getVert i.1,
    fun i j h => Fin.ext (hc.getVert_injOn' (hi i) (hi j) h)⟩
  refine ⟨r,w,hr,fun i => ?_⟩
  change G.Adj (p.getVert i.1) (p.getVert (rimNext i).1)
  have h := p.adj_getVert_succ (show i.1 < p.length by omega)
  by_cases hh : i.1+1 < r+3
  · simpa [rimNext,hh] using h
  · have hl : i.1+1=p.length := by omega
    rw [rimNext,dite_eq_right hh]
    simp only [hl,p.getVert_length] at h
    simpa only [Fin.val_zero,getVert_zero] using h

end JSP960.BookPrivateCavity

