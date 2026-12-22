module

public import TrueFourCycleDirectIncidentResidual
public import TrueFourCycleDirectMixedGateIdentity
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Set
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity
open scoped Classical
noncomputable section

/-- Four nonincident indicator expenses suffice even though the nuisances
occur on one shared tape and both short bits depend on that same tape. -/
theorem direct_two_nuisance_mixed_scan_budget
    (g : Graph) (full pre rest : List Offer) (hSplit : full=pre++rest)
    (hG : g.Nodup) (A B : Offer) (hne : A≠B) (opp e f d : Edge)
    (hOppA : opp∈A.edges) (hOppB : opp∈B.edges)
    (hA : f∈A.edges) (hB : d∈B.edges) :
    let fa := full.filter fun T=>decide (T≠B)
    let pa := pre.filter fun T=>decide (T≠B)
    let fb := full.filter fun T=>decide (T≠A)
    let pb := pre.filter fun T=>decide (T≠A)
    let fo := full.filter fun T=>decide (T≠A ∧ T≠B)
    let po := pre.filter fun T=>decide (T≠A ∧ T≠B)
    probabilityBit (physicalMixedBit g full pre e f d) ≤
      probabilityBit (physicalMixedBit g fo po e f d)+
      (probabilityBit (decide (physicalEdgeBit g fa e≠physicalEdgeBit g fo e))+
       probabilityBit (decide (physicalEdgeBit g pa d≠physicalEdgeBit g po d)))+
      (probabilityBit (decide (physicalEdgeBit g fb e≠physicalEdgeBit g fo e))+
       probabilityBit (decide (physicalEdgeBit g pb f≠physicalEdgeBit g po f))) := by
  classical
  intro fa pa fb pb fo po
  have hFilter (ls : List Offer) :
      ((ls.filter fun T=>decide (T≠B)).filter fun T=>decide (T≠A)) =
        ls.filter (fun T=>decide (T≠A ∧ T≠B)) ∧
      ((ls.filter fun T=>decide (T≠A)).filter fun T=>decide (T≠B)) =
        ls.filter (fun T=>decide (T≠A ∧ T≠B)) := by
    constructor
    · rw [List.filter_filter]
      congr 1
    · rw [List.filter_filter]
      congr 1
      funext T
      by_cases hA' : T=A <;> by_cases hB' : T=B <;> simp [hA',hB']
  have hp (b : Bool) : 0≤probabilityBit b := by cases b <;> norm_num [probabilityBit]
  have hBare (q r : List Offer) :
      physicalMixedBit g q r e f d=physicalMixedBit g q r e d f := by
    simp [physicalMixedBit,Bool.and_assoc,Bool.and_left_comm,Bool.and_comm]
  rcases direct_two_nuisance_keeps_both_cutoffs_in_one_branch g full pre rest hSplit hG
    A B hne opp hOppA hOppB with hOffA|hOffB
  · have hF : scan g full=scan g fb := hOffA.1
    have hP : scan g pre=scan g pb := hOffA.2
    have h0 : physicalMixedBit g full pre e f d=physicalMixedBit g fb pb e f d := by
      simp only [physicalMixedBit,physicalEdgeBit,hF,hP]
    rw [h0,hBare fb pb]
    have h1 := direct_one_nuisance_mixed_upper g fb pb hG B e d f hB
    change probabilityBit (physicalMixedBit g fb pb e d f) ≤
      probabilityBit (physicalMixedBit g
        (fb.filter fun T=>decide (T≠B)) (pb.filter fun T=>decide (T≠B)) e d f)+
      probabilityBit (decide (physicalEdgeBit g fb e≠physicalEdgeBit g
        (fb.filter fun T=>decide (T≠B)) e))+
      probabilityBit (decide (physicalEdgeBit g pb f≠physicalEdgeBit g
        (pb.filter fun T=>decide (T≠B)) f)) at h1
    have hhF : fb.filter (fun T=>decide (T≠B))=fo := (hFilter full).2
    have hhP : pb.filter (fun T=>decide (T≠B))=po := (hFilter pre).2
    rw [hhF,hhP,←hBare fo po] at h1
    linarith [hp (decide (physicalEdgeBit g fa e≠physicalEdgeBit g fo e)),
      hp (decide (physicalEdgeBit g pa d≠physicalEdgeBit g po d))]
  · have hF : scan g full=scan g fa := hOffB.1
    have hP : scan g pre=scan g pa := hOffB.2
    have h0 : physicalMixedBit g full pre e f d=physicalMixedBit g fa pa e f d := by
      simp only [physicalMixedBit,physicalEdgeBit,hF,hP]
    rw [h0]
    have h1 := direct_one_nuisance_mixed_upper g fa pa hG A e f d hA
    change probabilityBit (physicalMixedBit g fa pa e f d) ≤
      probabilityBit (physicalMixedBit g
        (fa.filter fun T=>decide (T≠A)) (pa.filter fun T=>decide (T≠A)) e f d)+
      probabilityBit (decide (physicalEdgeBit g fa e≠physicalEdgeBit g
        (fa.filter fun T=>decide (T≠A)) e))+
      probabilityBit (decide (physicalEdgeBit g pa d≠physicalEdgeBit g
        (pa.filter fun T=>decide (T≠A)) d)) at h1
    have hhF : fa.filter (fun T=>decide (T≠A))=fo := (hFilter full).1
    have hhP : pa.filter (fun T=>decide (T≠A))=po := (hFilter pre).1
    rw [hhF,hhP] at h1
    linarith [hp (decide (physicalEdgeBit g fb e≠physicalEdgeBit g fo e)),
      hp (decide (physicalEdgeBit g pb f≠physicalEdgeBit g po f))]

end
end JSP960.TrueFourCycle
