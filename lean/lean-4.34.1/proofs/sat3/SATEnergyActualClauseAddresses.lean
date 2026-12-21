module

public import SATEnergyActualRootedClause
@[expose] public section

/-!
# Literal port names of the actual clause-rooted tree

Names are inherited from physical addresses. The root joins the three
actual halves; every other clause joins its owner to two distinct real
children. Each literal is expressed in its variable's parent-sign frame.
-/
noncomputable section
open scoped Classical
open MeasureTheory Finset
namespace Response.SATModel.EnergyBridge

abbrev PhysicalRootVariable := Fin 3 × TapeAddress
abbrev PhysicalRootClause := Option (PhysicalRootVariable × Bool × ℕ)
abbrev RootClauseScene := BareTriple × MarkedTriple

def tripleBareAt (p : BareTriple) (i : Fin 3) : WholeHalf :=
  if i.val = 0 then p.1 else if i.val = 1 then p.2.1 else p.2.2

def tripleMarkAt (p : MarkedTriple) (i : Fin 3) : MarkedPath :=
  if i.val = 0 then p.1 else if i.val = 1 then p.2.1 else p.2.2

theorem tripleBareAt_measurable (i : Fin 3) : Measurable (fun p => tripleBareAt p i) := by
  by_cases h : i.val=0
  · simpa [tripleBareAt,h] using
      (measurable_fst : Measurable (Prod.fst : BareTriple → WholeHalf))
  · by_cases h' : i.val=1
    · simpa [tripleBareAt,h,h',Function.comp_def] using
        (measurable_fst.comp (measurable_snd : Measurable (Prod.snd : BareTriple → _)))
    · simpa [tripleBareAt,h,h',Function.comp_def] using
        (measurable_snd.comp (measurable_snd : Measurable (Prod.snd : BareTriple → _)))

def rootVariableExists (p : BareTriple) (v : PhysicalRootVariable) : Prop :=
  v.2 ∈ boundedAddresses v.2.length (tripleBareAt p v.1)

def rootChildCount (p : BareTriple) (v : PhysicalRootVariable) (s : Bool) : ℕ :=
  (actualArm (walkHalves (tripleBareAt p v.1) v.2) s).1

def rootClauseExists (p : BareTriple) : PhysicalRootClause → Prop
  | none => True
  | some (v,s,j) => rootVariableExists p v ∧ j < rootChildCount p v s

theorem rootVariableExists_measurable (v : PhysicalRootVariable) :
    Measurable (fun p => rootVariableExists p v) :=
  (measurable_finset_mem v.2).comp ((boundedAddresses_measurable v.2.length).comp
    (tripleBareAt_measurable v.1))

theorem rootChildCount_measurable (v : PhysicalRootVariable) (s : Bool) :
    Measurable (fun p => rootChildCount p v s) :=
  (actualArm_count_measurable s).comp ((walkHalves_measurable v.2).comp (tripleBareAt_measurable v.1))

theorem rootClauseExists_measurable (c : PhysicalRootClause) :
    Measurable (fun p => rootClauseExists p c) := by
  rcases c with (_|⟨v,s,j⟩)
  · exact measurable_const
  · exact (rootVariableExists_measurable v).and
      (measurableSet_setOfPred.mp (measurableSet_lt measurable_const (rootChildCount_measurable v s)))

def namedRootPort (c : PhysicalRootClause) (i : Fin 3) : PhysicalRootVariable × Bool :=
  match c with
  | none => ((i,[]),true)
  | some (v,s,j) =>
    if i.val=0 then (v,!s)
    else ((v.1,v.2 ++ [(s,j,decide (i.val=2))]),true)

theorem append_mem_boundedAddresses (p : WholeHalf) (l : TapeAddress) (a : HalfAddress) :
    l ++ [a] ∈ boundedAddresses (l.length+1) p ↔
      l ∈ boundedAddresses l.length p ∧
        a.2.1 < (actualArm (walkHalves p l) a.1).1 := by
  induction l generalizing p with
  | nil =>
    rw [List.nil_append,cons_mem_boundedAddresses]
    simp [walkHalves]
  | cons b l ih =>
    change b::(l ++ [a]) ∈ boundedAddresses ((l.length+1)+1) p ↔
      b::l ∈ boundedAddresses (l.length+1) p ∧ _
    rw [cons_mem_boundedAddresses,cons_mem_boundedAddresses,ih]
    exact and_assoc.symm

theorem namedRootPort_exists {p : BareTriple} {c : PhysicalRootClause} (h : rootClauseExists p c)
    (i : Fin 3) : rootVariableExists p (namedRootPort c i).1 := by
  cases c with
  | none => exact nil_mem_boundedAddresses 0 (tripleBareAt p i)
  | some c =>
    rcases c with ⟨v,s,j⟩
    by_cases hi : i.val=0
    · simpa [namedRootPort,hi] using h.1
    · simp only [namedRootPort,hi,ite_false,rootVariableExists,List.length_append,List.length_cons,List.length_nil]
      exact (append_mem_boundedAddresses (tripleBareAt p v.1) v.2 (s,j,decide (i.val=2))).mpr ⟨h.1,h.2⟩

theorem namedRootPort_distinct (c : PhysicalRootClause) :
    Function.Injective (fun i => (namedRootPort c i).1) := by
  intro i j h
  cases c with
  | none => exact congrArg Prod.fst h
  | some c =>
    rcases c with ⟨v,s,k⟩
    by_cases hi : i.val=0
    · by_cases hj : j.val=0
      · exact Fin.ext (hi.trans hj.symm)
      · have hlen := congrArg (fun w : PhysicalRootVariable => w.2.length) h
        simp [namedRootPort,hi,hj] at hlen
    · by_cases hj : j.val=0
      · have hlen := congrArg (fun w : PhysicalRootVariable => w.2.length) h
        simp [namedRootPort,hi,hj] at hlen
      · have htail := congrArg (fun w : PhysicalRootVariable => w.2) h
        have ht : [(s,k,decide (i.val=2))] = [(s,k,decide (j.val=2))] := by
          apply List.append_cancel_left (as := v.2)
          simpa [namedRootPort,hi,hj] using htail
        have hiff : i.val=2 ↔ j.val=2 := by simpa using ht
        apply Fin.ext
        by_cases he : i.val=2
        · exact he.trans (hiff.mp he).symm
        · have hj' : j.val≠2 := fun hh => he (hiff.mpr hh)
          have hI := i.isLt
          have hJ := j.isLt
          omega

#print axioms rootClauseExists_measurable
#print axioms namedRootPort_exists
#print axioms namedRootPort_distinct
end Response.SATModel.EnergyBridge