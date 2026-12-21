module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostPathTraceAt
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

theorem degree_gate_oriented_trace_labels (e : ℕ×ℕ) (B : List (ℕ×Bool)) :
    (degreeGateOrientedTrace e B).map Prod.snd = B.map Prod.fst := by
  induction B generalizing e with
  | nil => rfl
  | cons z B ih => simp [degreeGateOrientedTrace,ih]

theorem degree_gate_trace_pair_next (e : ℕ×ℕ) (B : List (ℕ×Bool)) (i : ℕ)
    (prev cur : (ℕ×ℕ)×ℕ) (b : ℕ×Bool)
    (hB : B[i]?=some b)
    (hPrev : (degreeGateOrientedTrace e B)[i]?=some prev)
    (hCur : (degreeGateOrientedTrace e B)[i+1]?=some cur) :
    cur.1 = (if b.2 then prev.1.1 else prev.1.2,prev.2) := by
  have hL := congrArg (fun L : List ℕ => L[i]?) (degree_gate_oriented_trace_labels e B)
  dsimp only at hL
  rw [List.getElem?_map,List.getElem?_map,hB,hPrev] at hL
  have hZ : prev.2=b.1 := Option.some.inj hL
  have h := degree_gate_oriented_trace_at_successor e B i b prev hB hPrev
  rw [hCur] at h
  cases hh : B[i+1]? with
  | none => simp [hh] at h
  | some c =>
    rw [hh] at h
    change some cur = some (degreeGateOrientedNext prev.1 b,c.1) at h
    have he := congrArg Prod.fst (Option.some.inj h)
    simpa [degreeGateOrientedNext,hZ] using he

theorem degree_gate_trace_pair_root (e : ℕ×ℕ) (B : List (ℕ×Bool)) (z : (ℕ×ℕ)×ℕ)
    (h : (degreeGateOrientedTrace e B)[0]?=some z) : z.1=e := by
  cases B with
  | nil => cases h
  | cons b B => exact (congrArg Prod.fst (Option.some.inj h)).symm

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
