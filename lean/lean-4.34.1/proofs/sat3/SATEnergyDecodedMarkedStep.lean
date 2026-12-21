module

public import SATEnergyActualMarkedReservoir
public import SATEnergyDecodedReader
public import SATEnergyExplorationScale
@[expose] public section

/-!
# One literal physical read in the decoded finite state

The boundary here is a deterministic queue instruction: on each
physical fibre, a hole/old-owner and a successful marked next owner
must update the abstract reader in the prescribed way. This file
identifies the conditional law and pays its actual three charges plus
empirical mark error. It does not posit tree-independence on a fibre.
-/
noncomputable section
open scoped Classical BigOperators
open Finset Response.ER Response.ER.Pins Response.SATGraph
namespace Response.SATModel.EnergyBridge

variable {S A V Z M : Type} [Fintype S] [Fintype A] [Fintype Z] [Fintype M]
  {rev : A → A} {col : S → A} {stock : A → ℕ}

abbrev EncodedTrace (S : Type) (L : ℕ) := Fin L → Option (S × S)

def encodeTrace (L : ℕ) (xs : List (S × S)) : EncodedTrace S L := fun i => xs[i.val]?

omit [Fintype S] in
theorem encodeTrace_eq_iff (L : ℕ) {xs ys : List (S × S)}
    (hx : xs.length≤L) (hy : ys.length≤L) :
    encodeTrace L xs=encodeTrace L ys ↔ xs=ys := by
  constructor
  · intro h
    apply List.ext_getElem?
    intro i
    by_cases hi : i<L
    · exact congrFun h ⟨i,hi⟩
    · have hu : L ≤ i := by omega
      rw [List.getElem?_eq_none (hx.trans hu),List.getElem?_eq_none (hy.trans hu)]
  · rintro rfl
    rfl

def physicalTrace (L : ℕ) (next : List (S × S) → S)
    (n : ℕ) (P : Pairing.Pool rev col stock) : EncodedTrace S L :=
  encodeTrace L (mateTrace P.val next n)

omit [Fintype A] in
theorem physicalTrace_fibre (L : ℕ) (next : List (S × S) → S)
    {n : ℕ} (hn : n≤L) (P Q : Pairing.Pool rev col stock) :
    physicalTrace L next n Q=physicalTrace L next n P ↔
      mateTrace Q.val next n=mateTrace P.val next n :=
  encodeTrace_eq_iff L (by rwa [mateTrace_length]) (by rwa [mateTrace_length])

set_option maxHeartbeats 1200000 in
theorem decoded_actual_marked_step
    (L : ℕ) (next : List (S × S) → S) {n : ℕ} (hn : n≤L)
    (P : Pairing.Pool rev col stock)
    (observe : ℕ → EncodedTrace S L → M)
    (owner : S → V) (seen : Finset V) (d : ℕ)
    (tag : S → Z) (q : Probe.Law Z) (advance : M → Option Z → M)
    (fresh : traceSource P next n ∉ tracePins P.val next n)
    (opposite : rev (col (traceSource P next n))≠col (traceSource P next n))
    (stockSmall : stock (col (traceSource P next n)) <
      Fintype.card (UnseenColour col (tracePins P.val next n) (col (traceSource P next n))))
    (hdeg : ∀ v∈seen,(univ.filter fun s => owner s=v).card≤d)
    (update : ∀ Q : Pairing.Pool rev col stock,mateTrace Q.val next n=mateTrace P.val next n →
      observe (n+1) (physicalTrace L next (n+1) Q) =
        advance (observe n (physicalTrace L next n P))
          (if Q.val.Hole (traceSource P next n) then none else
            if owner (Q.val.mate (traceSource P next n))∈seen then none
            else some (tag (Q.val.mate (traceSource P next n)))))
    (g : M → ℝ) (hg0 : ∀ m,0≤g m) (hg1 : ∀ m,g m≤1) :
    letI : Nonempty (Pairing.Pool rev col stock) := ⟨P⟩
    let x := traceSource P next n
    let old := tracePins P.val next n
    let a := physicalTrace L next n P
    |Probe.avg (decodedTransition (Probe.uniform (Pairing.Pool rev col stock)) (physicalTrace L next) observe n a) g -
      Probe.avg q (fun z => g (advance (observe n a) (some z)))| ≤
      ((stock (col x) : ℝ)/Fintype.card (UnseenColour col old (col x)) +
        ((blockedOpposite rev col x old).card : ℝ)/Fintype.card (FullOpposite rev col x) +
        ((seen.card*d : ℕ) : ℝ)/Fintype.card (FullOpposite rev col x)) +
        (∑ z,|(markCount (fun y : FullOpposite rev col x => tag y.val) z : ℝ)/
          Fintype.card (FullOpposite rev col x)-q.w z|)/2 := by
  dsimp only
  let _ : Nonempty (Pairing.Pool rev col stock) := ⟨P⟩
  let x := traceSource P next n
  let old := tracePins P.val next n
  let a := physicalTrace L next n P
  let v := observe n a
  let J : Pairing.Pool rev col stock → ℝ := fun Q => if Q.val.Hole x then g (advance v none) else
    if owner (Q.val.mate x)∈seen then g (advance v none) else g (advance v (some (tag (Q.val.mate x))))
  let p := Probe.uniform (Pairing.Pool rev col stock)
  have hp : keep (fun Q : Pairing.Pool rev col stock => physicalTrace L next n Q=a) =
      keep (fun Q => mateTrace Q.val next n=mateTrace P.val next n) := by
    apply congrArg keep
    funext Q
    exact propext (physicalTrace_fibre L next hn P Q)
  have hf : Probe.avg (decodedTransition p (physicalTrace L next) observe n a) g =
      Probe.avg (Pins.after p (keep (fun Q => mateTrace Q.val next n=mateTrace P.val next n))) J := by
    unfold decodedTransition actualTransition
    rw [Response.SATGraph.avg_push,Response.SATGraph.avg_push,hp]
    let _ : Nonempty {Q : Pairing.Pool rev col stock // mateTrace Q.val next n=mateTrace P.val next n} :=
      ⟨⟨P,rfl⟩⟩
    rw [uniform_actual_history_fibre,uniform_actual_history_fibre]
    have hR (Q : {Q : Pairing.Pool rev col stock // mateTrace Q.val next n=mateTrace P.val next n}) :
        g (observe (n+1) (physicalTrace L next (n+1) Q.val)) = J Q.val := by
      rw [update Q.val Q.property]
      unfold J
      split_ifs <;> rfl
    simp_rw [hR]
  rw [hf]
  exact actual_adaptive_marked_read_gap P next n fresh opposite stockSmall owner seen d hdeg tag q
    (fun z => g (advance v (some z))) (g (advance v none)) (g (advance v none))
    (fun _ => hg0 _) (fun _ => hg1 _) (hg0 _) (hg1 _) (hg0 _) (hg1 _)

#print axioms physicalTrace_fibre
#print axioms decoded_actual_marked_step
end Response.SATModel.EnergyBridge
