module

public import SATReverseVariablePanelKernel
public import SATEnergyShapeFrontier
@[expose] public section

/-! Realize a panel in the domain of the decoder. This is a
deterministic totalization, not a claim of positive mass or consistency
in the infinite tree law. -/
noncomputable section
open scoped Classical
open MeasureTheory Finset Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

variable {d : ℕ}

def fakeHalf (x : ∀ k : Fin (d+1),BareShape k.val) : WholeHalf :=
  fun n=>if h : n<d+1 then fixedWindow n (x ⟨n,h⟩) (fun _=>0)
    else Classical.choice (inferInstance : Nonempty WholeHalf) n

theorem fakeHalf_read (x : ∀ k : Fin (d+1),BareShape k.val) (k : Fin (d+1)) :
    readBareShape k.val (fakeHalf x k.val)=x k := by
  rw [fakeHalf,dite_eq_left k.isLt,fixedWindow_shape]

def fakeClause (x : ClausePanel d) : WholeClauseHalf :=
  (fakeHalf (d:=d) (fun k=>(x.1 k).1),fakeHalf (d:=d) (fun k=>(x.1 k).2))

theorem fakeClause_read (x : ClausePanel d) (k : Fin (d+1)) :
    bareChildShape k.val (fakeClause x)=x.1 k := by
  simp only [bareChildShape,fakeClause,fakeHalf_read]

def panelArm (P : StarPanel d) (s : Bool) := if s then P.1 else P.2

def fakeStar (P : StarPanel d) : WholeStar := (rawRead fakeClause P.1,rawRead fakeClause P.2)

theorem fakeStar_arm (P : StarPanel d) (s : Bool) :
    originalSignArm (fakeStar P) s=rawRead fakeClause (panelArm P s) := by cases s <;> rfl

def fakeAddresses (P : StarPanel d) : TrueAddressCode :=
  univ.biUnion fun s : Bool=>univ.biUnion fun i : Fin (panelArm P s).1=>
    if ((panelArm P s).2 i).2 then {[(s,i.val,false)],[(s,i.val,true)]} else ∅

theorem fakeAddresses_read (P : StarPanel d) (s : Bool) (i : Fin (panelArm P s).1)
    (b : Bool) : [(s,i.val,b)] ∈ fakeAddresses P ↔ ((panelArm P s).2 i).2=true := by
  constructor
  · intro h
    obtain ⟨t,_,ht⟩:=mem_biUnion.mp h
    obtain ⟨j,_,hj⟩:=mem_biUnion.mp ht
    split at hj
    · rename_i he
      simp only [mem_insert,mem_singleton,List.cons.injEq,Prod.mk.injEq] at hj
      have hs : s=t := by rcases hj with h|h <;> exact h.1.1
      have hi : i.val=j.val := by rcases hj with h|h <;> exact h.1.2.1
      subst t
      have hij := Fin.ext hi
      subst j
      exact he
    · simp at hj
  · intro h
    refine mem_biUnion.mpr ⟨s,mem_univ _,mem_biUnion.mpr ⟨i,mem_univ _,?_⟩⟩
    rw [ite_eq_left h]
    cases b <;> simp

def fakePath (P : StarPanel d) : MarkedPath :=
  fun _=>(Classical.choice (inferInstance : Nonempty WholeHalf),fakeAddresses P)

theorem fakePath_read (P : StarPanel d) (s : Bool) (i : Fin (panelArm P s).1) :
    namedRootClauseHit s i.val (fakePath P)=((panelArm P s).2 i).2 := by
  simp [namedRootClauseHit,warningRead,fakePath,fakeAddresses_read]

def fakeWorld (P : StarPanel d) : RootVariableWorld := (fakeStar P,fakePath P)

theorem fakeWorld_armPanel (P : StarPanel d) (s : Bool) :
    armPanel d s (fakeWorld P)=panelArm P s := by
  have ha : armPanel d s (fakeWorld P) =
      ⟨(panelArm P s).1,fun i=>(fun k : Fin (d+1)=> bareChildShape k.val
          (fakeClause ((panelArm P s).2 i)),namedRootClauseHit s i.val (fakePath P))⟩ := by
    cases s <;> rfl
  rw [ha]
  refine congrArg (Sigma.mk (β:=fun n=>Fin n→ClausePanel d) (panelArm P s).1) ?_
  funext i
  exact Prod.ext (funext (fakeClause_read _)) (fakePath_read P s i)

theorem panelWord_total (P : StarPanel d) : panelWord d P=actualVariableSignedWord d (fakeWorld P) := by
  have h : starPanel d (fakeWorld P)=P :=
    Prod.ext (fakeWorld_armPanel P true) (fakeWorld_armPanel P false)
  exact (congrArg (panelWord d) h.symm).trans (panelWord_actual d _)

#print axioms panelWord_total
end Response.SATModel.ReverseReport
