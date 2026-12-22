module

public import CriticalQueryActualKeptDisjoint
public import CriticalQueryReducedPieceNormalization
public import Mathlib.Data.Finset.Sort
@[expose] public section

/-! A short parent is the only edge within a normalized component. A
mixed connector contributes a new unbiased start rather than joining
two such components. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable
noncomputable section

def decreasingForestRoot {I : Type*}
    (pa : I→Option I) (idx : I→ℕ) (hDecr : ∀ i j,pa i=some j→idx j < idx i) (i : I) : I :=
  match _hh : pa i with
  | none => i
  | some j => decreasingForestRoot pa idx hDecr j
termination_by idx i
decreasing_by exact hDecr _ _ _hh

theorem decreasing_forest_root_parent {I : Type*}
    (pa : I→Option I) (idx : I→ℕ) (hD : ∀ i j,pa i=some j→idx j < idx i)
    (i j : I) (h : pa i=some j) :
    decreasingForestRoot pa idx hD i=decreasingForestRoot pa idx hD j := by
  rw [decreasingForestRoot,h]

theorem decreasing_forest_root_has_no_parent {I : Type*}
    (pa : I→Option I) (idx : I→ℕ) (hD : ∀ i j,pa i=some j→idx j < idx i) (i : I) :
    pa (decreasingForestRoot pa idx hD i)=none := by
  have H : ∀ m i,idx i=m→pa (decreasingForestRoot pa idx hD i)=none := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro i hI
      cases hp : pa i with
      | none =>
        rw [decreasingForestRoot,hp]
        exact hp
      | some j =>
        rw [decreasing_forest_root_parent pa idx hD i j hp]
        exact ih (idx j) (hI ▸ hD _ _ hp) j rfl
  exact H (idx i) i rfl

def ReducedStencilSource.shortVertex {F : AbstractOrdinalFIFO} {I : Type*}
    {pos : I→ℕ} {x : I} (z : ReducedStencilSource F pos x) : Option I :=
  match z with
  | .short y _ _ => some y
  | _ => none

theorem reduced_stencil_short_vertex_lower {F : AbstractOrdinalFIFO} {I : Type*}
    {pos : I→ℕ} {x : I} (z : ReducedStencilSource F pos x) {y : I} (h : z.shortVertex=some y) :
    pos y < pos x := by
  cases z <;> simp [ReducedStencilSource.shortVertex] at h
  rename_i b hb het
  subst y
  exact hb

variable {A : AbstractOrdinalFIFO} {hA : ordinalInvariant A} {S : Finset (Fin A.known)} {m : ℕ}
local notation "Kept" => (Subtype (fun x : ↥(actualOrdinalHull A S) => x ∈ actualKeptOrdinalHull A hA S m))

def actualPieceRoot (i : Kept) : Kept :=
  decreasingForestRoot (fun z=>(certifiedActualKeptSource z).shortVertex) actualKeptOrdinalRank
    (fun i _ h=>reduced_stencil_short_vertex_lower (certifiedActualKeptSource i) h) i

theorem actual_piece_root_of_short_parent (i j : Kept)
    (h : (certifiedActualKeptSource i).shortVertex=some j) :
    actualPieceRoot i=actualPieceRoot j :=
  decreasing_forest_root_parent _ _ _ i j h

def actualPieceFiber (b : Kept) : Finset Kept := univ.filter (fun i=>actualPieceRoot i=b)

def actualPieceOrder (b : Kept) : Fin (actualPieceFiber b).card ≃o ↥(actualPieceFiber b) :=
  (actualPieceFiber b).orderIsoOfFin rfl

def actualPieceNode (b : Kept) (i : Fin (actualPieceFiber b).card) : Kept :=
  (actualPieceOrder b i).val

theorem actual_piece_node_root (b : Kept) (i : Fin (actualPieceFiber b).card) :
    actualPieceRoot (actualPieceNode b i)=b :=
  (mem_filter.mp (actualPieceOrder b i).property).2

theorem actual_piece_node_strict (b : Kept) :
    StrictMono (fun i=>actualKeptOrdinalRank (actualPieceNode b i)) := by
  intro i j h
  have hh := (actualPieceOrder b).strictMono h
  exact hh

theorem actual_piece_sigma_injective : Function.Injective
    (fun q : Sigma (fun b : Kept=>(Fin (actualPieceFiber b).card))=>actualPieceNode q.1 q.2) := by
  rintro ⟨b,i⟩ ⟨c,j⟩ h
  dsimp only at h
  have hc : b=c := (actual_piece_node_root b i).symm.trans ((congrArg actualPieceRoot h).trans
    (actual_piece_node_root c j))
  subst c
  have hj : i=j := (actualPieceOrder b).injective (Subtype.ext h)
  subst j
  rfl

def actualPieceSourceCert (b : Kept) (i : Fin (actualPieceFiber b).card) :
    {src : ReducedStencilSource A (fun j=>actualKeptOrdinalRank (actualPieceNode b j)) i //
      (∀ k,src.touches k↔(certifiedActualKeptSource (actualPieceNode b i)).touches k) ∧
      (match src with | .mixed s _ _ => s=m | _ => True)} := by
  have hM := (certified_actual_source_routes (actualPieceNode b i)).1
  cases hS : certifiedActualKeptSource (actualPieceNode b i) with
  | root h => exact ⟨.root h,fun _=>Iff.rfl,True.intro⟩
  | mixed l path h =>
    refine ⟨.mixed l path h,fun _=>Iff.rfl,?_⟩
    rwa [hS] at hM
  | short y hL hP =>
    have hy : actualPieceRoot y=b :=
      (actual_piece_root_of_short_parent (actualPieceNode b i) y (by rw [hS]; rfl)).symm.trans
        (actual_piece_node_root b i)
    let z : ↥(actualPieceFiber b) := ⟨y,mem_filter.mpr ⟨mem_univ _,hy⟩⟩
    let j := (actualPieceOrder b).symm z
    have hh : actualPieceNode b j=y := congrArg Subtype.val ((actualPieceOrder b).apply_symm_apply z)
    have hD := congrArg actualKeptOrdinalRank hh
    have hlt : actualKeptOrdinalRank (actualPieceNode b j) < actualKeptOrdinalRank (actualPieceNode b i) := by
      rwa [hD]
    have he : A.parent (actualKeptOrdinalRank (actualPieceNode b i))=
        some (actualKeptOrdinalRank (actualPieceNode b j)) := by
      rwa [hD]
    exact ⟨.short j hlt he,fun _=>Iff.rfl,True.intro⟩

def actualPieceSource (b : Kept) (i : Fin (actualPieceFiber b).card) :
    ReducedStencilSource A (fun j=>actualKeptOrdinalRank (actualPieceNode b j)) i :=
  (actualPieceSourceCert b i).val

theorem actual_piece_source_compatible (b : Kept) (i : Fin (actualPieceFiber b).card) :
    (∀ k,(actualPieceSource b i).touches k↔(certifiedActualKeptSource (actualPieceNode b i)).touches k) ∧
      (match actualPieceSource b i with | .mixed s _ _ => s=m | _ => True) :=
  (actualPieceSourceCert b i).property

#print axioms actualPieceSource
#print axioms actual_piece_sigma_injective
end
end JSP960.CriticalQuery.FixedSample
