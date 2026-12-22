module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostTraceNext
public import BookPrivateCavitySameMStaticTrueDegreeGateHostPlanRecognize
public import BookPrivateCavitySameMStaticTrueDegreeGateHostForkPlan
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

def degreeGatePhysicalForkMergedLabels (e : ℕ×ℕ) (V W : DegreeGateWord) (k : ℕ) :=
  degreeGateOrientedWords e V ++ (degreeGateOrientedWords e W).drop k

def degreeGatePhysicalForkMergedTrace (e : ℕ×ℕ) (V W : DegreeGateWord) (k : ℕ) :=
  degreeGateOrientedTrace e (degreeGateOrientedWords e V) ++
    (degreeGateOrientedTrace e (degreeGateOrientedWords e W)).drop k

theorem degree_gate_fork_merge_labels_length (e : ℕ×ℕ) (V W : DegreeGateWord) (k : ℕ)
    (hk : k≤V.length) :
    (degreeGatePhysicalForkMergedLabels e V W k).length=k+(V.length-k)+(W.length-k) := by
  simp [degreeGatePhysicalForkMergedLabels,Nat.add_sub_of_le hk]

def degreeGatePhysicalForkCode (e : ℕ×ℕ) (V W : DegreeGateWord) (k : ℕ) (hk : k≤V.length) :
    DegreeGateForkPlanCode k (V.length-k) (W.length-k) :=
  (fun i => ((degreeGatePhysicalForkMergedLabels e V W k)[i.val]'(by
    rw [degree_gate_fork_merge_labels_length e V W k hk]
    exact i.isLt)).2,degreeGateOrientedLastBit e (k-1) W)

theorem degree_gate_physical_fork_replay_exact (e : ℕ×ℕ) (V W : DegreeGateWord) (k : ℕ)
    (hk : k≤V.length) (hw : k≤W.length) (hShared : ∀ i<k,DegreeGateSharedIndex V W i) :
    let B := degreeGatePhysicalForkMergedLabels e V W k
    let P := degreeGateForkPlan k (V.length-k) (W.length-k) (degreeGatePhysicalForkCode e V W k hk)
    degreeGateHostPlanReplay e P (B.map Prod.fst) = degreeGatePhysicalForkMergedTrace e V W k := by
  intro B P
  let L := degreeGateOrientedWords e V
  let R := degreeGateOrientedWords e W
  let X := degreeGateOrientedTrace e L
  let Y := degreeGateOrientedTrace e R
  let Z := degreeGatePhysicalForkMergedTrace e V W k
  have hX : X.length=V.length := by simp [X,L,degree_gate_oriented_trace_length]
  have hY : Y.length=W.length := by simp [Y,R,degree_gate_oriented_trace_length]
  have hZ : Z.length=k+(V.length-k)+(W.length-k) := by
    change (X++Y.drop k).length=_
    simp [hX,hY,Nat.add_sub_of_le hk]
  have hZB : Z.map Prod.snd=B.map Prod.fst := by
    change (X++Y.drop k).map Prod.snd=(L++R.drop k).map Prod.fst
    simp [X,Y,List.map_drop,degree_gate_oriented_trace_labels]
  change degreeGateHostPlanReplay e P (B.map Prod.fst)=Z
  rw [←hZB]
  apply degree_gate_host_plan_replay_of_relations
  intro i
  let j := i.val
  have hj : j<Z.length := i.isLt
  have hx : j<k+(V.length-k)+(W.length-k) := hZ ▸ hj
  have hTake : (Z.take j).length=j := by simp [Nat.min_eq_left hj.le]
  have hLk : k+(V.length-k)=V.length := Nat.add_sub_of_le hk
  have hZL (j : ℕ) (h : j<V.length) : Z[j]?=X[j]? := by
    change (X++Y.drop k)[j]?=X[j]?
    rw [List.getElem?_append_left (by rwa [hX])]
  have hZR (j : ℕ) (h : V.length≤j) : Z[j]?=Y[k+(j-V.length)]? := by
    change (X++Y.drop k)[j]?=_
    rw [List.getElem?_append_right (by rwa [hX]),List.getElem?_drop,hX]
  have hBL (j : ℕ) (h : j<V.length) : B[j]?=L[j]? := by
    change (L++R.drop k)[j]?=L[j]?
    rw [List.getElem?_append_left (by simpa [L] using h)]
  have hBR (j : ℕ) (h : V.length≤j) : B[j]?=R[k+(j-V.length)]? := by
    change (L++R.drop k)[j]?=_
    rw [List.getElem?_append_right (by simpa [L] using h), List.getElem?_drop]
    simp [L]
  let z := Z[j]'hj
  change z.1=degreeGateHostPlanParent e P (Z.take j)
  have hz : Z[j]?=some z := List.getElem?_eq_getElem hj
  unfold degreeGateHostPlanParent
  rw [hTake]
  have hP : P j = degreeGateForkPlan k (V.length-k) (W.length-k) (degreeGatePhysicalForkCode e V W k hk) j := rfl
  rw [hP]
  unfold degreeGateForkPlan
  rw [dite_eq_left hx]
  by_cases hF : j=V.length
  · rw [ite_eq_left (hF.trans hLk.symm)]
    rw [hZR _ hF.ge,hF,Nat.sub_self,add_zero] at hz
    by_cases h0 : k=0
    · rw [ite_eq_left h0]
      exact degree_gate_trace_pair_root e R z (h0 ▸ hz)
    · rw [ite_eq_right h0]
      have hlt : k-1<j := by omega
      dsimp only
      rw [List.getElem?_take_of_lt hlt,hZL _ (by omega)]
      have hS := degree_gate_oriented_shared_birth e V W (k-1) (hShared _ (by omega))
      change X[k-1]?=Y[k-1]? at hS
      rw [hS]
      have hp : k-1<Y.length := by rw [hY]; omega
      have hb : k-1<R.length := by simp [R]; omega
      rw [List.getElem?_eq_getElem hp]
      have hz' : Y[(k-1)+1]?=some z := by simpa only [show k-1+1=k by omega] using hz
      have hb' : R[k-1]?=some R[k-1] := List.getElem?_eq_getElem hb
      have H := degree_gate_trace_pair_next e R (k-1) Y[k-1] z R[k-1] hb'
        (List.getElem?_eq_getElem hp) hz'
      have hBit : (degreeGatePhysicalForkCode e V W k hk).2 = R[k-1].2 := by
        simp [degreeGatePhysicalForkCode,degreeGateOrientedLastBit,←show R=degreeGateOrientedWords e W by rfl,hb']
      simpa only [hBit] using H
  · rw [ite_eq_right (fun h=>hF (h.trans hLk))]
    by_cases h0 : j=0
    · rw [ite_eq_left h0]
      have hV : 0<V.length := by omega
      rw [hZL _ (by omega),h0] at hz
      exact degree_gate_trace_pair_root e L z hz
    · rw [ite_eq_right h0]
      have hlt : j-1<j := by omega
      dsimp only
      rw [List.getElem?_take_of_lt hlt]
      have hSel : (degreeGatePhysicalForkCode e V W k hk).1 ⟨j-1,by omega⟩ =
          (B[j-1]?.map Prod.snd).getD false := by
        have hB : j-1<B.length := by rw [degree_gate_fork_merge_labels_length e V W k hk]; omega
        rw [List.getElem?_eq_getElem hB]
        rfl
      rw [hSel]
      by_cases hLV : j<V.length
      · rw [hZL _ hLV] at hz
        rw [hZL _ (by omega),hBL _ (by omega)]
        have hp : j-1<X.length := by rw [hX]; omega
        have hb : j-1<L.length := by simp [L]; omega
        rw [List.getElem?_eq_getElem hp,List.getElem?_eq_getElem hb]
        have hz' : X[(j-1)+1]?=some z := by simpa only [show j-1+1=j by omega] using hz
        exact degree_gate_trace_pair_next e L (j-1) X[j-1] z L[j-1]
          (List.getElem?_eq_getElem hb) (List.getElem?_eq_getElem hp) hz'
      · have hjV : V.length≤j-1 := by omega
        rw [hZR _ (by omega)] at hz
        rw [hZR _ hjV,hBR _ hjV]
        let v := k+(j-1-V.length)
        have hp : v<Y.length := by rw [hY]; dsimp [v]; omega
        have hb : v<R.length := by simp [R,v]; omega
        change z.1 = (match Y[v]? with
          | none => e
          | some (b,w) => (if (R[v]?.map Prod.snd).getD false then b.1 else b.2,w))
        rw [List.getElem?_eq_getElem hp,List.getElem?_eq_getElem hb]
        have hz' : Y[v+1]?=some z := by
          simpa only [show v+1=k+(j-V.length) by dsimp [v]; omega] using hz
        exact degree_gate_trace_pair_next e R v Y[v] z R[v]
          (List.getElem?_eq_getElem hb) (List.getElem?_eq_getElem hp) hz'

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
