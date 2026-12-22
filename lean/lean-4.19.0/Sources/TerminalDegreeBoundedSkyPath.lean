module

public import TerminalDegreeActualSharedPathLaw
@[expose] public section

/-! Only histories before the last interpreted trial need valid
conditional laws; all others may use a harmless continuation. -/
namespace JSP960.TerminalDegreeAdaptive
open Finset CriticalQuery CriticalQuery.Predictable CriticalQuery.Reference
noncomputable section
variable {E V A B : Type*}
theorem degree_bounded_conditional_atoms_product [Fintype E] [DecidableEq E] [Fintype V]
    (P : FiniteLaw (E→V)) (run : List (A×B)→A→(E→V)→B)
    (k : List (A×B)→A→B→ℝ) (h : List (A×B))
    (R : ℕ) (hOne : ∀ obs a b,obs.length<R→
      probability P (degreeFitsHistory run h (obs++[(a,b)]))=
        probability P (degreeFitsHistory run h obs)*k (obs.reverse++h) a b)
    (obs : List (A×B)) (hR : obs.length≤R) :
    probability P (degreeFitsHistory run h obs)=
      degreeSequentialProducts (fun h (a,b)=>k h a b) h obs := by
  classical
  induction obs using List.reverseRecOn with
  | nil =>
    have h0 : degreeFitsHistory run h []=(fun _=>True) := by
      funext x
      simp [degreeFitsHistory,degreeTrials]
    rw [h0,probability_const,ite_true]
    rfl
  | append_singleton rest w ih =>
    obtain ⟨a,b⟩:=w
    have hh : rest.length<R := by
      simp only [List.length_append,List.length_singleton] at hR
      omega
    rw [hOne _ _ _ hh,ih hh.le,degree_product_append]

theorem degree_path_observe_length {X : Type*} (n : ℕ) (w : Path X n) :
    (degreePathObserve n w).length=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [degreePathObserve,ih w.2]

theorem degree_actual_bounded_shared_path_law [Fintype E] [DecidableEq E] [Fintype V]
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (P : FiniteLaw (E→V)) (S : FiniteLaw A) (K : List (A×B)→A→FiniteLaw B)
    (run : List (A×B)→A→(E→V)→B)
    (n : ℕ) (hOne : ∀ obs a b,obs.length<n→
      probability P (degreeFitsHistory run [] (obs++[(a,b)]))=
        probability P (degreeFitsHistory run [] obs)*(K obs.reverse a).mass b)
    :
    mapLaw (terminalSeedWitnessLaw P S n) (fun o=>degreePathAudit run o.1 n [] o.2) =
      pathLaw (fun h=>join S (K h)) [] n := by
  classical
  apply eqLaw_of_mass
  funext w
  rw [←reference_event_atom,reference_event_mapLaw]
  have hA : (fun (z : (E→V)×Path A n)=>degreePathAudit run z.1 n [] z.2=w)=(fun z=>
      z.2=degreePathSeeds n w ∧ degreeFitsHistory run [] (degreePathObserve n w) z.1) := by
    funext z
    exact propext (degree_path_audit_atom run z.1 n [] z.2 w)
  change eventProb (terminalSeedWitnessLaw P S n) (fun z=>degreePathAudit run z.1 n [] z.2=w)=_
  rw [hA]
  change probability (terminalSeedWitnessLaw P S n) _=_
  unfold terminalSeedWitnessLaw
  rw [probability_join]
  have hT (x : E→V) :
      probability (pathLaw (fun _=>S) [] n) (fun s=>
      s=degreePathSeeds n w ∧ degreeFitsHistory run [] (degreePathObserve n w) x)=
        if degreeFitsHistory run [] (degreePathObserve n w) x then
          (pathLaw (fun _=>S) [] n).mass (degreePathSeeds n w) else 0 := by
    split
    · simp only [*,and_true]
      exact reference_event_atom (pathLaw (fun _=>S) [] n) (degreePathSeeds n w)
    · simp [*,probability_const]
  simp_rw [hT]
  have hTran (x : E→V) :
      P.mass x*(if degreeFitsHistory run [] (degreePathObserve n w) x then
        (pathLaw (fun _=>S) [] n).mass (degreePathSeeds n w) else 0) =
      (pathLaw (fun _=>S) [] n).mass (degreePathSeeds n w) *
        (if degreeFitsHistory run [] (degreePathObserve n w) x then P.mass x else 0) := by
    split <;> simp [mul_comm]
  simp_rw [hTran,←mul_sum]
  change _ * probability P (degreeFitsHistory run [] (degreePathObserve n w))=_
  have hh := degree_path_observe_length n w
  rw [degree_bounded_conditional_atoms_product P run (fun h a b=>(K h a).mass b) [] n
    (by simpa using hOne) _ hh.le]
  exact degree_seed_coeff_multiply S K n [] w

#print axioms degree_actual_bounded_shared_path_law
end
end JSP960.TerminalDegreeAdaptive
