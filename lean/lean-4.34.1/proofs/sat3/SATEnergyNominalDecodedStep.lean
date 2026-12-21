module

public import SATEnergyNominalActualRead
public import SATEnergyNominalEventCode
@[expose] public section

/-! Adaptively compare the original physical root report to its finite ideal reader.
This is not a population limit: the charge is still paid on the given tape. -/
noncomputable section
open scoped Classical BigOperators
open Finset Response.ER Response.ER.Pins Response.SATGraph Response.SATGraph.Bipartite Response.SATGraph.Slate
namespace Response.SATModel.EnergyBridge
open SocketQueue

variable {A X D : Type} [Fintype A] [Fintype X] {n u p : ℕ} [NeZero n] [NeZero (u*3)]
variable (G : Garden A X D (u*3)) (v : Inventory p u) (tape : Fin n → X)
variable {stock : Bool×A → ℕ}

def idealNominalTransition (L : ℕ) (start : List (SideMark X u×ℕ))
    (m : EncodedEvents (NominalEvent X u) L) : Probe.Law (EncodedEvents (NominalEvent X u) L) :=
  Response.SATGraph.push
    (nominalRootRead G (((decodeEvents L m).foldl (nominalAdvance v) start).head?.map Prod.fst))
    (appendEvent L m)

set_option maxHeartbeats 2200000 in
theorem actualNominal_decoded_step (L : ℕ)
    (q : SocketQueue (MacroSocket n u) (MacroOwner n u p)) (hq : Valid (macroOwnerOf v) ∅ q)
    (dummy : MacroSocket n u)
    (P : Pairing.Pool Bipartite.flip (col (book G.left tape) (book G.right tape)) stock) (k : ℕ)
    (hk : k<L) (D : ℕ) (hdeg : ∀ o : MacroOwner n u p,(univ.filter fun s => macroOwnerOf v s=o).card≤D)
    (hstock : let next := scheduledSource (macroOwnerOf v) (macroOwnerSockets v) q dummy
      let z := physicalQueue (macroOwnerOf v) (macroOwnerSockets v) q (mateTrace P.val next k)
      let x := traceSource P next k
      z.todo≠[] → stock (col (book G.left tape) (book G.right tape) x) <
        Nat.card (UnseenColour (col (book G.left tape) (book G.right tape))
          (tracePins P.val next k) (col (book G.left tape) (book G.right tape) x)))
    (f : EncodedEvents (NominalEvent X u) L → ℝ) (h0 : ∀ z,0≤f z) (h1 : ∀ z,f z≤1) :
    letI : Nonempty (Pairing.Pool Bipartite.flip (col (book G.left tape) (book G.right tape)) stock) := ⟨P⟩
    let next := scheduledSource (macroOwnerOf v) (macroOwnerSockets v) q dummy
    let z := physicalQueue (macroOwnerOf v) (macroOwnerSockets v) q (mateTrace P.val next k)
    let x := traceSource P next k
    let a := physicalTrace L next k P
    let m := observeNominalReport v tape L q a
    |Probe.avg (decodedTransition (Probe.uniform (Pairing.Pool Bipartite.flip
        (col (book G.left tape) (book G.right tape)) stock)) (physicalTrace L next)
        (fun _ => observeNominalReport v tape L q) k a) f -
      Probe.avg (idealNominalTransition G v L (markQueue tape q.todo) m) f| ≤
        if z.todo=[] then 0 else nominalEventCharge G tape P next k x z.owners.card D := by
  dsimp only
  let l := book G.left tape
  let r := book G.right tape
  let _ : Nonempty (Pairing.Pool Bipartite.flip (col l r) stock) := ⟨P⟩
  let next := scheduledSource (macroOwnerOf v) (macroOwnerSockets v) q dummy
  let tr := mateTrace P.val next k
  let z := physicalQueue (macroOwnerOf v) (macroOwnerSockets v) q tr
  let x := traceSource P next k
  let a := physicalTrace L next k P
  let m := observeNominalReport v tape L q a
  let pool := Probe.uniform (Pairing.Pool Bipartite.flip (col l r) stock)
  let visit := fun e => f (appendEvent L m e)
  let fibre := fun Q : Pairing.Pool Bipartite.flip (col l r) stock => mateTrace Q.val next k=tr
  let read := fun Q : Pairing.Pool Bipartite.flip (col l r) stock => visit (actualNominalEvent v tape z (x,Q.val.mate x))
  change |Probe.avg (decodedTransition pool (physicalTrace L next)
      (fun _ => observeNominalReport v tape L q) k a) f -
    Probe.avg (idealNominalTransition G v L (markQueue tape q.todo) m) f|≤_
  have hp : keep (fun Q : Pairing.Pool Bipartite.flip (col l r) stock => physicalTrace L next k Q=a) =
      keep fibre := by
    apply congrArg keep
    funext Q
    exact propext (physicalTrace_fibre L next hk.le P Q)
  have hf : Probe.avg (decodedTransition pool (physicalTrace L next)
        (fun _ => observeNominalReport v tape L q) k a) f =
      Probe.avg (Pins.after pool (keep fibre)) read := by
    unfold decodedTransition actualTransition
    rw [Response.SATGraph.avg_push,Response.SATGraph.avg_push,hp]
    let _ : Nonempty {Q : Pairing.Pool Bipartite.flip (col l r) stock // fibre Q} := ⟨⟨P,rfl⟩⟩
    rw [uniform_actual_history_fibre,uniform_actual_history_fibre]
    have h (Q : {Q : Pairing.Pool Bipartite.flip (col l r) stock // fibre Q}) :
        f (observeNominalReport v tape L q (physicalTrace L next (k+1) Q.val)) = read Q.val := by
      have hQ : mateTrace Q.val.val next k=tr := Q.property
      unfold physicalTrace
      rw [mateTrace,hQ]
      change f (observeNominalReport v tape L q (encodeTrace L (tr++[(x,Q.val.val.mate x)])))=_
      rw [observeNominalReport_append v tape L q]
      · rfl
      · rw [show tr.length=k by exact mateTrace_length P.val next k]
        exact hk
    simp_rw [h]
  have hhead : (decodeEvents L m).foldl (nominalAdvance v) (markQueue tape q.todo) =
      markQueue tape z.todo := by
    symm
    apply observeNominalReport_queue v tape L q tr
    rw [show tr.length=k by exact mateTrace_length P.val next k]
    exact hk.le
  rw [hf,idealNominalTransition,Response.SATGraph.avg_push,hhead]
  change |Probe.avg (Pins.after pool (keep fibre)) read -
    Probe.avg (nominalRootRead G ((markQueue tape z.todo).head?.map Prod.fst)) visit| ≤ _
  exact nominalPhysicalActual_step G v tape q hq dummy P k D hdeg hstock visit
    (fun _ => h0 _) (fun _ => h1 _)

#print axioms actualNominal_decoded_step
end Response.SATModel.EnergyBridge
