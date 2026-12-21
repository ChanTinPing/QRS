module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostPlanRecognize
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

def degreeGateReindexPlan (P : ℕ → Option (ℕ×Bool)) (Z : List ℕ) (i : ℕ) :
    Option (ℕ×Bool) :=
  Z[i]?.bind fun j => (P j).map fun z => (Z.idxOf z.1,z.2)

def degreeGateReindexTrace (F : List ((ℕ×ℕ)×ℕ)) (Z : List ℕ) :
    List ((ℕ×ℕ)×ℕ) := Z.map fun j => F[j]?.getD ((0,0),0)

theorem degree_gate_reindex_plan_recognize (e : ℕ×ℕ) (P : ℕ→Option (ℕ×Bool))
    (F : List ((ℕ×ℕ)×ℕ)) (Z : List ℕ)
    (hF : ∀ i : Fin F.length,F[i.val].1=degreeGateHostPlanParent e P (F.take i.val))
    (hValid : ∀ j∈Z,j<F.length)
    (hO : ∀ i j b,P i=some (j,b)→ j < i)
    (hValid' : ∀ i∈Z,∀ j b,P i=some (j,b)→j∈Z)
    (hChron : ∀ i∈Z,∀ j b,P i=some (j,b)→ Z.idxOf j < Z.idxOf i)
    (hZ : Z.Nodup) :
    let W := degreeGateReindexTrace F Z
    degreeGateHostPlanReplay e (degreeGateReindexPlan P Z) (W.map Prod.snd)=W := by
  intro W
  apply degree_gate_host_plan_replay_of_relations
  intro i
  have hI : i.val<Z.length := by simpa [W,degreeGateReindexTrace] using i.isLt
  let u := Z[i.val]
  have hU : u∈Z := List.getElem_mem hI
  have hu := hValid u hU
  have hIx : Z.idxOf u=i.val := List.idxOf_getElem hZ i.val hI
  have hCur : W[i.val]=F[u] := by
    simp [W,degreeGateReindexTrace,u,List.getElem?_eq_getElem hu]
  have H := hF ⟨u,hu⟩
  change _ = _ at H
  rw [hCur,H]
  unfold degreeGateHostPlanParent
  have hTake : (W.take i.val).length=i.val := by simp [Nat.min_eq_left i.isLt.le]
  have hOld : (F.take u).length=u := by simp [Nat.min_eq_left hu.le]
  rw [hOld,hTake,degreeGateReindexPlan,List.getElem?_eq_getElem hI]
  change _ = (match (P u).map (fun z => (Z.idxOf z.1,z.2)) with
    | none => e
    | some (j,b) => match (W.take i.val)[j]? with
      | none => e
      | some (ee,w) => (if b then ee.1 else ee.2,w))
  cases hp : P u with
  | none => rfl
  | some w =>
    obtain ⟨j,b⟩ := w
    have hjOld : j<u := hO u j b hp
    have hjZ : j∈Z := hValid' u hU j b hp
    have hj := hValid j hjZ
    have hjNew : Z.idxOf j < i.val := hIx ▸ hChron u hU j b hp
    change (match (F.take u)[j]? with
      | none => e
      | some (ee,w) => (if b then ee.1 else ee.2,w)) =
      (match (W.take i.val)[Z.idxOf j]? with
      | none => e
      | some (ee,w) => (if b then ee.1 else ee.2,w))
    rw [List.getElem?_take_of_lt hjOld,List.getElem?_take_of_lt hjNew]
    have hWj : W[Z.idxOf j]?=F[j]? := by
      dsimp [W,degreeGateReindexTrace]
      rw [List.getElem?_map,List.getElem?_idxOf hjZ,List.getElem?_eq_getElem hj]
      simp [List.getElem?_eq_getElem hj]
    rw [hWj]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
