module

public import CriticalQueryReferenceVisibleCoarsen
@[expose] public section

namespace JSP960.CriticalQuery.Reference
open Finset Predictable
noncomputable section
variable {Ω A : Type*}

def referenceGraphHistory (out : ℕ→Ω→A) : ℕ→Ω→List A
  | 0,_ => []
  | n+1,x => out n x::referenceGraphHistory out n x

def referenceGraphReportPath (out : ℕ→Ω→A) : (n : ℕ)→ℕ→Ω→Path A n
  | 0,_,_ => PUnit.unit
  | n+1,k,x => (out k x,referenceGraphReportPath out n (k+1) x)

variable [Fintype Ω] [Fintype A] [DecidableEq A]

theorem reference_event_atom {X : Type*} [Fintype X] (p : FiniteLaw X) (x : X) :
    eventProb p (·=x)=p.mass x := by
  classical
  unfold eventProb
  rw [sum_eq_single x]
  · simp
  · intro y _ hy; simp [hy]
  · simp

omit [DecidableEq A] in
/-- Push the finite law of a single fixed reference graph to its row
report path. Exact row laws on the observed history fibers give the
usual sequential pathLaw, despite adaptive queries. Zero-mass histories
cost nothing: all hypotheses are unnormalized. -/
theorem reference_graph_visible_path_cylinder (p : FiniteLaw Ω) (out : ℕ→Ω→A)
    (K : List A→FiniteLaw A)
    (hOne : ∀ k h a,eventProb p (fun x => referenceGraphHistory out k x=h∧out k x=a)=
      eventProb p (fun x => referenceGraphHistory out k x=h)*(K h).mass a)
    (n k : ℕ) (h : List A) (w : Path A n) :
    eventProb p (fun x => referenceGraphHistory out k x=h∧referenceGraphReportPath out n k x=w)=
      eventProb p (fun x => referenceGraphHistory out k x=h)*(pathLaw K h n).mass w := by
  induction n generalizing k h with
  | zero =>
    cases w
    simp [referenceGraphReportPath,pathLaw,nilLaw]
    apply congrArg (eventProb p)
    funext x
    exact propext (and_iff_left rfl)
  | succ n ih =>
    have hL : (fun x => referenceGraphHistory out k x=h ∧
        referenceGraphReportPath out (n+1) k x=w)=
      (fun x => referenceGraphHistory out (k+1) x=w.1::h ∧
        referenceGraphReportPath out n (k+1) x=w.2) := by
      funext x
      apply propext
      change (_ ∧ (out k x,referenceGraphReportPath out n (k+1) x)=w) ↔
        (out k x::referenceGraphHistory out k x=w.1::h ∧ _)
      erw [List.cons.injEq,Prod.ext_iff]
      dsimp only
      tauto
    have hH : (fun x => referenceGraphHistory out (k+1) x=w.1::h)=
      (fun x => referenceGraphHistory out k x=h∧out k x=w.1) := by
      funext x
      dsimp [referenceGraphHistory]
      simp only [List.cons.injEq,and_comm]
    rw [hL,ih,hH,hOne]
    change _=eventProb p (fun x => referenceGraphHistory out k x=h)*
      ((K h).mass w.1*(pathLaw K (w.1::h) n).mass w.2)
    ring

theorem reference_graph_visible_path_law (p : FiniteLaw Ω) (out : ℕ→Ω→A)
    (K : List A→FiniteLaw A)
    (hOne : ∀ k h a,eventProb p (fun x => referenceGraphHistory out k x=h∧out k x=a)=
      eventProb p (fun x => referenceGraphHistory out k x=h)*(K h).mass a)
    (n : ℕ) :
    mapLaw p (referenceGraphReportPath out n 0)=pathLaw K [] n := by
  apply eqLaw_of_mass
  funext w
  have H := reference_graph_visible_path_cylinder p out K hOne n 0 [] w
  have hE : (fun x => referenceGraphHistory out 0 x=[] ∧ referenceGraphReportPath out n 0 x=w)=
      (fun x => referenceGraphReportPath out n 0 x=w) := by
    funext x
    simp [referenceGraphHistory]
  have hH : (fun x : Ω => referenceGraphHistory out 0 x=[])=fun _ => True := by
    funext x
    simp [referenceGraphHistory]
  rw [←reference_event_atom (mapLaw p (referenceGraphReportPath out n 0)) w,reference_event_mapLaw]
  rw [hE,hH,eventProb_true,one_mul] at H
  exact H

end
end JSP960.CriticalQuery.Reference
