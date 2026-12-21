module

public import BookPrivateCavitySameMStaticTrueDegreeGateChronologicalRecursion
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

/-- Before a positive candidate, the literal chronological prefix is
exactly the strict threshold cut. Distinct zero-priority candidates
may tie without affecting this identity. -/
theorem degree_gate_positive_prefix_filter {ι : Type*} (clock : ι→ℝ) (A : List ι)
    (hA : A.Nodup) (hOrder : A.Pairwise (fun x y=>clock x≤clock y)) (k : ℕ)
    (t : ι) (ht : A[k]?=some t) (hPositive : 0<clock t)
    (hTie : ∀ q∈A,q≠t→0<clock t→clock q≠clock t) :
    A.take k=A.filter (fun q=>decide (clock q<clock t)) := by
  induction A generalizing k with
  | nil => simp at ht
  | cons q A ih =>
    have hNd := List.nodup_cons.mp hA
    have hOrd := List.pairwise_cons.mp hOrder
    cases k with
    | zero =>
      have hqt : q=t := by simpa using ht
      subst q
      simp only [List.take_zero,List.filter_cons,lt_irrefl,decide_false,if_false]
      symm
      apply List.filter_eq_nil_iff.mpr
      intro x hx
      simpa using (not_lt_of_ge (hOrd.1 x hx))
    | succ k =>
      have hTail : A[k]?=some t := ht
      have hT : t∈A := List.mem_of_getElem? hTail
      have hQ : q≠t := fun h=>hNd.1 (h.symm ▸ hT)
      have hqt : clock q<clock t := lt_of_le_of_ne (hOrd.1 t hT) (hTie q (by simp) hQ hPositive)
      have hs := ih hNd.2 hOrd.2 k hTail (fun x hx=>hTie x (by simp [hx]))
      simp [List.filter_cons,hqt,hs]

theorem degree_gate_chronological_positive_child (s : DegreeGateCoverChart) (hs : DegreeGateTreeChart s)
    (mask : Offer→Bool) (clock : Offer→ℝ) (A : List Offer)
    (hA : ∀ t∈A,t∈s.roster) (hN : A.Nodup) (hOrder : A.Pairwise (fun x y=>clock x≤clock y))
    (G : Finset Edge) (hG : G⊆s.graph.toFinset) (t : Offer) (k : ℕ) (ht : A[k]?=some t)
    (hp : 0<clock t) (hTie : ∀ q∈A,q≠t→0<clock t→clock q≠clock t) (hOff : mask t=false)
    (e : Edge) (he : e∈s.graph) (hChild : degreeGateBirthChild t e) :
    e∈degreeGateSetScan mask (A.take k) G ↔
      degreeGateChildTapeEvent s hs mask (A.filter (fun q=>decide (clock q<clock t))) G e := by
  have hTr := degree_gate_child_prefix_scan s hs mask (A.take k)
    (fun q h=>hA q (List.mem_of_mem_take h)) G hG t (hA t (List.mem_of_getElem? ht)) hOff e he hChild
  simpa only [degreeGateChildTapeEvent,←degree_gate_positive_prefix_filter clock A hN hOrder k t ht hp hTie] using hTr
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
