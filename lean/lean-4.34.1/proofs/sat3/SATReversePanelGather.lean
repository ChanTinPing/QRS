module

public import SATReverseTowerVariable
public import SATReversePanelRealization
@[expose] public section

noncomputable section
open scoped Classical
open MeasureTheory Response.SATModel.EnergyBridge Response.SATModel.CensusReturn
namespace Response.SATModel.ReverseReport

variable {d m n : ℕ} {v : List RouteDigit}

def gatherArray {k : ℕ} (x : Fin m → ShapesAt k) (y : Fin n → ShapesAt k) :
    SocketBit m n → BareShape k
  | (⟨false,i⟩,false) => (x i).1
  | (⟨false,i⟩,true) => (x i).2
  | (⟨true,i⟩,false) => (y i).1
  | (⟨true,i⟩,true) => (y i).2

theorem assemble_gather {k : ℕ} (x : Fin m → ShapesAt k) (y : Fin n → ShapesAt k) :
    assemble (gatherArray x y) = (⟨m,x⟩,⟨n,y⟩) := rfl

theorem gatherLeft {k : ℕ} (x x' : Fin m → ShapesAt k) (y : Fin n → ShapesAt k)
    (i : Fin m) (h : PairCensored k v (x i) (x' i)) (ho : ∀ j,j≠i → x j=x' j) :
    Censored (k+1) ((false,i.val)::v) (⟨m,x⟩,⟨n,y⟩) (⟨m,x'⟩,⟨n,y⟩) := by
  apply PairCensored.up (a:=⟨false,i⟩) (gatherArray x y) (gatherArray x' y) h
  rintro ⟨⟨_|_,j⟩,b⟩ hn
  · have hj : j≠i := by intro h; subst j; exact hn rfl
    cases b <;> simp only [gatherArray,ho j hj]
  · cases b <;> rfl

theorem gatherRight {k : ℕ} (x : Fin m → ShapesAt k) (y y' : Fin n → ShapesAt k)
    (i : Fin n) (h : PairCensored k v (y i) (y' i)) (ho : ∀ j,j≠i → y j=y' j) :
    Censored (k+1) ((true,i.val)::v) (⟨m,x⟩,⟨n,y⟩) (⟨m,x⟩,⟨n,y'⟩) := by
  apply PairCensored.up (a:=⟨true,i⟩) (gatherArray x y) (gatherArray x y') h
  rintro ⟨⟨_|_,j⟩,b⟩ hn
  · cases b <;> rfl
  · have hj : j≠i := by intro h; subst j; exact hn rfl
    cases b <;> simp only [gatherArray,ho j hj]

def flatPanel (x : Fin m → ClausePanel d) (y : Fin n → ClausePanel d) : StarPanel d :=
    (⟨m,x⟩,⟨n,y⟩)

theorem gatherFake (k : Fin (d+1)) (x : Fin m → ClausePanel d) (y : Fin (n+1) → ClausePanel d)
    (j : Fin (n+1)) :
    readBareShape (k.val+1)
      (gatherStar (rawRead fakeClause ⟨m,x⟩,removeClausePort j.val
        (rawRead fakeClause ⟨n+1,y⟩)) (k.val+1)) =
      (⟨m,fun a=>(x a).1 k⟩,⟨n,fun a=>(y (j.succAbove a)).1 k⟩) := by
  rw [gather_bareShape_succ,rawRead_removeClausePort]
  have aux {l : ℕ} (a : Fin l → ClausePanel d) :
      rawRead (bareChildShape k.val) (rawRead fakeClause ⟨l,a⟩) =
        ⟨l,fun i=>(a i).1 k⟩ :=
    congrArg (Sigma.mk (β:=fun n=>Fin n→ShapesAt k.val) l) (funext (fun i=>fakeClause_read (a i) k))
  rw [aux,aux,eraseCountedPort,dite_eq_left j.isLt]
  rfl

theorem rawFake (k : Fin (d+1)) (x : Fin m → ClausePanel d) (i : Fin m) :
    bareChildShape k.val (rawClauseAt i.val (rawRead fakeClause ⟨m,x⟩))=(x i).1 k := by
  simp only [rawClauseAt,pickCounted,rawRead,dite_eq_left i.isLt,
    Bool.false_eq_true,ite_false,ite_true]
  exact fakeClause_read (x i) k

#print axioms gatherFake
end Response.SATModel.ReverseReport
