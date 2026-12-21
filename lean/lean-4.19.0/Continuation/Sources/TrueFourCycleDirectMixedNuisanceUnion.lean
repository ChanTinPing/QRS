module

public import TrueFourCycleDirectFirstAccepted
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

def physicalEdgeBit (g : Graph) (ls : List Offer) (e : Edge) : Bool :=
  decide (e∈(scan g ls).1)

def physicalMixedBit (g : Graph) (full pre : List Offer) (e f d : Edge) : Bool :=
  physicalEdgeBit g full e && physicalEdgeBit g pre f && physicalEdgeBit g pre d

def probabilityBit (b : Bool) : ℝ := if b then 1 else 0

/-- Among the two nuisance faces, choose a rejected one at the terminal
cutoff. Its absence then preserves the same short-time calculation as
well. This is the needed joint-time identity, not a union of independently
chosen masks at time 1 and time s. -/
theorem direct_two_nuisance_keeps_both_cutoffs_in_one_branch
    (g : Graph) (full pre rest : List Offer) (hSplit : full=pre++rest)
    (hG : g.Nodup) (U V : Offer) (hne : U≠V) (opp : Edge)
    (hU : opp∈U.edges) (hV : opp∈V.edges) :
    (scan g full=scan g (full.filter fun T=>decide (T≠U)) ∧
     scan g pre=scan g (pre.filter fun T=>decide (T≠U))) ∨
    (scan g full=scan g (full.filter fun T=>decide (T≠V)) ∧
     scan g pre=scan g (pre.filter fun T=>decide (T≠V))) := by
  classical
  have redact (W : Offer) (hW : W∉(scan g full).2) :
      scan g full=scan g (full.filter fun T=>decide (T≠W)) ∧
      scan g pre=scan g (pre.filter fun T=>decide (T≠W)) := by
    constructor
    · symm
      apply scan_filter_of_rejected
      intro T ht
      exact decide_eq_true (fun eq=>hW (eq ▸ ht))
    · symm
      apply scan_filter_of_rejected
      intro T ht
      exact decide_eq_true (fun eq=>hW (eq ▸
        (hSplit.symm ▸ accepted_earlier_in_final g pre rest T ht)))
  by_cases hA : U∈(scan g full).2
  · exact Or.inr (redact V (fun h=>scan_accepted_disjoint_edge g full hG U hA V h hne opp hU hV))
  · exact Or.inl (redact U hA)

/-- A nuisance face is incident to just one of the two short-cutoff
queries. That bit can only decrease. The other two possible changes are
ordinary one-face nonincident comparisons (one may be a diagonal). -/
theorem direct_one_nuisance_mixed_upper
    (g : Graph) (full pre : List Offer) (hG : g.Nodup)
    (U : Offer) (e f d : Edge) (hF : f∈U.edges) :
    let P := full.filter fun T=>decide (T≠U)
    let Q := pre.filter fun T=>decide (T≠U)
    probabilityBit (physicalMixedBit g full pre e f d) ≤
      probabilityBit (physicalMixedBit g P Q e f d)+
      probabilityBit (decide (physicalEdgeBit g full e≠physicalEdgeBit g P e))+
      probabilityBit (decide (physicalEdgeBit g pre d≠physicalEdgeBit g Q d)) := by
  classical
  intro P Q
  have hMono : physicalEdgeBit g pre f=true→physicalEdgeBit g Q f=true := by
    intro h
    apply decide_eq_true
    have hGate : ∀ T,decide (T=U)=true→f∈T.edges := by
      intro T hT
      rwa [of_decide_eq_true hT]
    have hS := native_incident_added_survival_le g pre hG f (fun T=>decide (T=U)) hGate
      (of_decide_eq_true h)
    have hQ : pre.filter (fun T=> !(decide (T=U)))=Q := by
      congr 1
      funext T
      by_cases h : T=U <;> simp [h]
    rwa [←hQ]
  have h := direct_mixed_three_bit_mask_upper
    (physicalEdgeBit g full e) (physicalEdgeBit g pre d) (physicalEdgeBit g pre f)
    (physicalEdgeBit g P e) (physicalEdgeBit g Q d) (physicalEdgeBit g Q f) hMono
  simpa [probabilityBit,physicalMixedBit,Bool.and_assoc,Bool.and_left_comm,Bool.and_comm] using h

end
end JSP960.TrueFourCycle
