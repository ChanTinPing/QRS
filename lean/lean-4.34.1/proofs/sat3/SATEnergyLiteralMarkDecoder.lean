module

public import SATEnergyDecodedMarkedStep
public import Response.ERLower.PairingStabilizer
@[expose] public section

/-!
# The realized visit decoder implements the literal marked-step update

Both the visited-owner list and the marked report are read by one
deterministic fold of the original physical trace. A repeated owner or
hole is a genuine 'no new mark' event; reusing a physical target is not
treated as an independent fresh owner. The fold supplies the decoding
hypothesis of the one-step comparison. Scheduling the next source can
now separately use the decoded visited state and an incidence queue.
-/
noncomputable section
open scoped Classical
open Finset Response.ER Response.SATGraph
namespace Response.SATModel.EnergyBridge

variable {S A V Z M : Type} [Fintype S]
variable {rev : A → A} {col : S → A} {stock : A → ℕ}

def unencodeTrace (L : ℕ) (a : EncodedTrace S L) : List (S × S) :=
  if h : ∃ xs : List (S × S),xs.length≤L ∧ encodeTrace L xs=a then
    Classical.choose h else []

omit [Fintype S] in
theorem unencode_encodeTrace (L : ℕ) (xs : List (S × S)) (hL : xs.length≤L) :
    unencodeTrace L (encodeTrace L xs)=xs := by
  let h : ∃ ys : List (S × S),ys.length≤L ∧ encodeTrace L ys=encodeTrace L xs := ⟨xs,hL,rfl⟩
  unfold unencodeTrace
  rw [dite_eq_left h]
  exact (encodeTrace_eq_iff L (Classical.choose_spec h).1 hL).mp (Classical.choose_spec h).2

def markVisit (owner : S → V) (tag : S → Z) (advance : M → Option Z → M)
    (old : Finset V × M) (e : S × S) : Finset V × M :=
  if e.2=e.1 then (old.1,advance old.2 none) else
    if owner e.2∈old.1 then (old.1,advance old.2 none)
    else (insert (owner e.2) old.1,advance old.2 (some (tag e.2)))

def readVisited (L : ℕ) (owner : S → V) (tag : S → Z) (advance : M → Option Z → M)
    (start : Finset V × M) (a : EncodedTrace S L) : Finset V × M :=
  (unencodeTrace L a).foldl (markVisit owner tag advance) start

theorem literal_visit_decoder_step (L : ℕ) (next : List (S × S) → S)
    {n : ℕ} (hL : n+1≤L) (P Q : Pairing.Pool rev col stock)
    (h : mateTrace Q.val next n=mateTrace P.val next n)
    (owner : S → V) (tag : S → Z) (advance : M → Option Z → M)
    (start : Finset V × M) :
    let old := readVisited L owner tag advance start (physicalTrace L next n P)
    let x := traceSource P next n
    (readVisited L owner tag advance start (physicalTrace L next (n+1) Q)).2 =
      advance old.2 (if Q.val.Hole x then none else if owner (Q.val.mate x)∈old.1 then none
        else some (tag (Q.val.mate x))) := by
  have hP : (mateTrace P.val next n).length≤L := by rw [mateTrace_length]; omega
  have hQ : (mateTrace Q.val next (n+1)).length≤L := by rwa [mateTrace_length]
  unfold readVisited physicalTrace
  rw [unencode_encodeTrace L _ hP,unencode_encodeTrace L _ hQ]
  rw [mateTrace,h,List.foldl_append,List.foldl_cons,List.foldl_nil]
  unfold markVisit
  simp only [traceSource,Response.ERLower.PairingOrbit.hole_iff_mate]
  split_ifs <;> rfl

#print axioms unencode_encodeTrace
#print axioms literal_visit_decoder_step
end Response.SATModel.EnergyBridge
