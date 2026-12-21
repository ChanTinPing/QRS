module

public import SATEnergyNominalDecodedStep
public import SATEnergyDecodedSupport
@[expose] public section

/-! A fixed root window: telescope conditionally on the entire original paired prefix,
then erase its physical names. The ideal reader sees only the already emitted marks. -/
noncomputable section
open scoped Classical BigOperators
open Finset Response.ER Response.ER.Pins Response.SATGraph Response.SATGraph.Bipartite Response.SATGraph.Slate
namespace Response.SATModel.EnergyBridge
open SocketQueue

variable {A X D : Type} [Fintype A] [Fintype X] {n u p : ℕ} [NeZero n] [NeZero (u*3)]
variable (G : Garden A X D (u*3)) (v : Inventory p u) (tape : Fin n → X)
variable {stock : Bool×A → ℕ}

set_option maxHeartbeats 1700000 in
theorem actualNominal_telescope (L : ℕ)
    (q : SocketQueue (MacroSocket n u) (MacroOwner n u p)) (hq : Valid (macroOwnerOf v) ∅ q)
    (dummy : MacroSocket n u)
    [Nonempty (Pairing.Pool Bipartite.flip (col (book G.left tape) (book G.right tape)) stock)]
    (D : ℕ) (hdeg : ∀ o : MacroOwner n u p,(univ.filter fun s => macroOwnerOf v s=o).card≤D)
    (B : ℝ) (hB : 0≤B)
    (budget : ∀ P : Pairing.Pool Bipartite.flip (col (book G.left tape) (book G.right tape)) stock,
      ∀ k<L, let next := scheduledSource (macroOwnerOf v) (macroOwnerSockets v) q dummy
      let z := physicalQueue (macroOwnerOf v) (macroOwnerSockets v) q (mateTrace P.val next k)
      let x := traceSource P next k
      z.todo≠[] →
        stock (col (book G.left tape) (book G.right tape) x) <
          Nat.card (UnseenColour (col (book G.left tape) (book G.right tape))
            (tracePins P.val next k) (col (book G.left tape) (book G.right tape) x)) ∧
        nominalEventCharge G tape P next k x z.owners.card D ≤ B)
    (f : EncodedEvents (NominalEvent X u) L → ℝ) (h0 : ∀ z,0≤f z) (h1 : ∀ z,f z≤1) :
    let next := scheduledSource (macroOwnerOf v) (macroOwnerSockets v) q dummy
    let pool := Probe.uniform (Pairing.Pool Bipartite.flip (col (book G.left tape) (book G.right tape)) stock)
    |Probe.avg pool (fun P => f (observeNominalReport v tape L q (physicalTrace L next L P))) -
      replacementRun (idealNominalTransition G v L (markQueue tape q.todo)) f L (encodeEvents L [])| ≤ L*B := by
  dsimp only
  let next := scheduledSource (macroOwnerOf v) (macroOwnerSockets v) q dummy
  let pool := Probe.uniform (Pairing.Pool Bipartite.flip (col (book G.left tape) (book G.right tape)) stock)
  let read : ℕ → EncodedTrace (MacroSocket n u) L → EncodedEvents (NominalEvent X u) L :=
    fun _ => observeNominalReport v tape L q
  let R := idealNominalTransition G v L (markQueue tape q.todo)
  let bill : ℕ → EncodedTrace (MacroSocket n u) L → ℝ := fun k _ => if k<L then B else 1
  have H := actual_decoded_reader_from_samples pool (physicalTrace L next) read R f h0 h1 bill
    (fun k P _ g hg0 hg1 => by
      by_cases hk : k<L
      · have h := actualNominal_decoded_step G v tape L q hq dummy P k hk D hdeg
          (fun live => (budget P k hk live).1) g hg0 hg1
        dsimp only at h ⊢
        rw [show bill k (physicalTrace L next k P)=B by simp [bill,hk]]
        apply h.trans
        split_ifs with hempty
        · exact hB
        · exact (budget P k hk hempty).2
      · simp only [bill,ite_eq_right hk]
        have he (a : Probe.Law (EncodedEvents (NominalEvent X u) L)) : Probe.avg a g≤1 :=
          (Probe.mono a (g := fun _ => 1) hg1).trans_eq (Probe.avg_const a _)
        refine abs_le.mpr ⟨?_,?_⟩
        · linarith [Probe.nonneg (decodedTransition pool (physicalTrace L next) read k
              (physicalTrace L next k P)) hg0, he (R (read k (physicalTrace L next k P)))]
        · linarith [he (decodedTransition pool (physicalTrace L next) read k
              (physicalTrace L next k P)), Probe.nonneg (R (read k (physicalTrace L next k P))) hg0]) L 0
  simp only [zero_add] at H
  unfold actualState at H
  rw [Response.SATGraph.avg_push,Response.SATGraph.avg_push] at H
  have hinit (P : Pairing.Pool Bipartite.flip (col (book G.left tape) (book G.right tape)) stock) :
      read 0 (physicalTrace L next 0 P)=encodeEvents L [] := by
    simp only [read,physicalTrace,mateTrace,observeNominalReport,
      unencode_encodeTrace L [] (Nat.zero_le L),List.foldl_nil]
  simp only [hinit,Probe.avg_const] at H
  have hsum : (∑ i∈range L,Probe.avg (Response.SATGraph.push pool (physicalTrace L next i)) (bill i))=L*B := by
    calc
      ∑ i∈range L,Probe.avg (Response.SATGraph.push pool (physicalTrace L next i)) (bill i) =
          ∑ _i∈range L,B := by
        apply sum_congr rfl
        intro i hi
        have hi' := mem_range.mp hi
        simp [bill,hi',Probe.avg_const]
      _ = L*B := by simp
  rw [hsum] at H
  exact H

#print axioms actualNominal_telescope
end Response.SATModel.EnergyBridge
