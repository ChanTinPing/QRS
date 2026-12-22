module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostAgeCut
public import BookPrivateCavitySameMStaticTrueDegreeGateHostRepeatScheduleExact
public import BookPrivateCavitySameMStaticTrueDegreeGateHostForkRecognize
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

theorem degree_gate_birth_age_indexed (L : List Offer) (s i : ℕ) (t : Offer)
    (hT : L[i]?=some t) : i∈degreeGateBirthAgeIndices L s ↔ t.c<s := by
  obtain ⟨hI,hEq⟩ := List.getElem?_eq_some_iff.mp hT
  simp [degreeGateBirthAgeIndices,hI,hEq]

private theorem degree_gate_fork_plan_cast (k l r l' r' : ℕ)
    (hl : l=l') (hr : r=r') (D : DegreeGateForkPlanCode k l r) :
    degreeGateForkPlan k l' r' (hl ▸ hr ▸ D) = degreeGateForkPlan k l r D := by
  subst l' r'
  rfl

private theorem degree_gate_replay_relations (e : ℕ×ℕ) (P : ℕ→Option (ℕ×Bool))
    (S : List ℕ) (F : List ((ℕ×ℕ)×ℕ)) (hF : degreeGateHostPlanReplay e P S=F)
    (i : Fin F.length) :
    F[i.val].1=degreeGateHostPlanParent e P (F.take i.val) := by
  subst F
  let j : Fin S.length := ⟨i.val,by simpa using i.isLt⟩
  have H := degree_gate_host_plan_replay_get e P S j
  have H' := degree_gate_host_plan_replay_take e P S j.val
  rw [←H'] at H
  exact H

theorem degree_gate_actual_repeat_order_replays (C : DegreeGateCoverChart) (hs : DegreeGateTreeChart C)
    (T : Finset Offer) (hT : degreeGateTyped C T) (e f : Edge) (he : e∈C.graph) (hf : f∈C.graph)
    (k : ℕ) (hK : k≤(degreeGateResourceAddress C hs e he).length)
    (hK' : k≤(degreeGateResourceAddress C hs f hf).length)
    (hCut : ∀ i,DegreeGateSharedIndex (degreeGateResourceAddress C hs e he)
      (degreeGateResourceAddress C hs f hf) i ↔ i<k) :
    let A := degreeGateAncestralBirths C hs e he
    let B := degreeGateAncestralBirths C hs f hf
    let L := A++B.drop k
    let V := degreeGateResourceAddress C hs e he
    let W := degreeGateResourceAddress C hs f hf
    let root := (C.φ 0,C.φ 1)
    let F := degreeGatePhysicalForkMergedTrace root V W k
    let D := degreeGatePhysicalForkCode root V W k hK
    let P := degreeGateForkPlan k (V.length-k) (W.length-k) D
    ∀ q∈L,
      let R := degreeGateBirthAgeIndices L q.c
      let Z := degreeGateRepeatSchedule L.length (L.idxOf q) R
      let J := degreeGateReindexTrace F Z
      degreeGateHostPlanReplay root (degreeGateReindexPlan P Z) (J.map Prod.snd)=J := by
  intro A B L V W root F D P q hq R Z J
  have hAV : V.length=A.length := degree_gate_chart_word_length C hs T hT e he
  have hBW : W.length=B.length := degree_gate_chart_word_length C hs T hT f hf
  have hF : F.length=L.length := by
    simp [F,L,degreeGatePhysicalForkMergedTrace,degree_gate_oriented_trace_length,hAV,hBW]
  have hAS := (degree_gate_ancestral_top_order C hs e he).2
  have hBS := (degree_gate_ancestral_top_order C hs f hf).2
  have hAt (i j : ℕ) (b : Bool) (x y : Offer) (hx : L[i]?=some x) (hy : L[j]?=some y)
      (h : P i=some (j,b)) : y.c<x.c := by
    have hl : V.length-k=A.length-k := congrArg (fun j=>j-k) hAV
    have hr : W.length-k=B.length-k := congrArg (fun j=>j-k) hBW
    let D' : DegreeGateForkPlanCode k (A.length-k) (B.length-k) := hl ▸ hr ▸ D
    have hPlan : degreeGateForkPlan k (A.length-k) (B.length-k) D'=P :=
      degree_gate_fork_plan_cast _ _ _ _ _ hl hr D
    exact degree_gate_fork_parent_strict_age A B k (hAV ▸ hK) (hBW ▸ hK') hAS hBS
      (fun u hu=>degree_gate_chart_share_ancestor_at C hs e f he hf u ((hCut u).mpr hu))
      D' i j b x y hx hy (hPlan.symm ▸ h)
  have hR : R⊆Finset.range F.length := by
    rw [hF]
    exact filter_subset _ _
  have hQ : L.idxOf q<F.length := hF.symm ▸ List.idxOf_lt_length_iff.mpr hq
  have hQ' : L.idxOf q∉R := by
    rw [degree_gate_birth_age_indexed L q.c (L.idxOf q) q (List.getElem?_idxOf hq)]
    exact Nat.lt_irrefl _
  have hO (i j : ℕ) (b : Bool) (h : P i=some (j,b)) : j < i :=
    degree_gate_fork_plan_chronological _ _ _ D i j b h
  have hSub (i : ℕ) (hu : i<L.length) (b : Bool) (j : ℕ) (h : P i=some (j,b)) :
      let t := L[i]
      j∈degreeGateBirthAgeIndices L t.c := by
    intro t
    have hj := (hO i j b h).trans hu
    rw [degree_gate_birth_age_indexed L t.c j L[j] (List.getElem?_eq_getElem hj)]
    exact hAt i j b t L[j] (List.getElem?_eq_getElem hu) (List.getElem?_eq_getElem hj) h
  have hA (i : ℕ) (hi : i∈R) (j : ℕ) (b : Bool) (h : P i=some (j,b)) : j∈R := by
    have hiL : i<L.length := mem_range.mp (mem_filter.mp hi).1
    have hiC : L[i].c<q.c := (degree_gate_birth_age_indexed L q.c i L[i]
      (List.getElem?_eq_getElem hiL)).mp hi
    have hjL : j<L.length := (hO i j b h).trans hiL
    have hjC : L[j].c<L[i].c := (degree_gate_birth_age_indexed L L[i].c j L[j]
      (List.getElem?_eq_getElem hjL)).mp (hSub i hiL b j h)
    exact (degree_gate_birth_age_indexed L q.c j L[j] (List.getElem?_eq_getElem hjL)).mpr
      (hjC.trans hiC)
  have hB (j : ℕ) (b : Bool) (h : P (L.idxOf q)=some (j,b)) : j∈R := by
    have hi : L.idxOf q<L.length := List.idxOf_lt_length_iff.mpr hq
    have hiQ : L[L.idxOf q]=q := List.getElem_idxOf hi
    have H := hSub (L.idxOf q) hi b j h
    change j∈degreeGateBirthAgeIndices L L[L.idxOf q].c at H
    rw [hiQ] at H
    exact H
  let CLabels := (degreeGatePhysicalForkMergedLabels root V W k).map Prod.fst
  have hReplay : degreeGateHostPlanReplay root P CLabels=F :=
    degree_gate_physical_fork_replay_exact root V W k hK hK' (fun i hi=>(hCut i).mpr hi)
  have hRel := degree_gate_replay_relations root P CLabels F hReplay
  have H := degree_gate_repeat_schedule_replays root P F (L.idxOf q) R hRel hQ hQ' hR hO hA hB
  simpa [hF,Z,J] using H

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
