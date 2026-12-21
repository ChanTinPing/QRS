module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedMixedFirstHit
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedPhysicalColumnK
@[expose] public section

namespace JSP960.BookPrivateCavity
open Set Finset JSP960.BookJointSurvival JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

theorem degree_gate_physical_mixed_first_source (g : Graph) (T : Finset Offer)
    (hw : ∀ q∈T,Eligible g q)
    (Z : CutFace T→CutEdge g→DegreeGateParameterJet) (Y : CutFace T→CutEdge g→CutFace T→DegreeGateParameterJet)
    (a h B D G K M N m n : ℝ) (ha : a∈Icc (0:ℝ) 1) (hh : 0<h)
    (hB : 0≤B) (hD : 0≤D) (_hG : 0≤G) (hK : 0≤K) (hM : 0≤M) (hN : 0≤N)
    (hm : 0≤m) (hn : 0≤n) (hKg : 2*G*h≤K) :
    let C := physicalCatalog g T hw
    let H := degree_gate_physical_catalog_incident g T hw
    let A := (C.degreeGateIncidence H).transition h
    (∀ e,((C.offers e).card:ℝ)/h≤G)→
    (∀ τ e q,q∈C.offers e→
      |Real.exp ((C.degreeGateParameterFaceExponent (Z τ) (Y τ) e q).v a)|≤B ∧
      |Real.exp ((C.degreeGateParameterFaceExponent (Z τ) (Y τ) e q).v a)-1|≤D ∧
      |Real.exp ((C.degreeGateParameterBranchExponent (Z τ) (Y τ) e q).v a)|≤B)→
    (∀ e,(∑ τ,|(Z τ e).d a|)≤M)→
    (∀ τ e,|(Z τ e).d a|≤m)→
    (∀ e q,q∈C.offers e→(∑ τ,|(Y τ e q).d a|)≤N ∧ ∀ τ,|(Y τ e q).d a|≤n ∧ (Y τ e q).v a≤1/2)→
    (∀ e,(∑ τ,|(C.degreeGateParameterLogForce τ (Z τ) (Y τ) h e).d a+
        A (fun r=>(Z τ r).d a) e|)≤G*(2*D*M+2*m*a*B*K+6*B*N+B*K)) ∧
    (∀ e q,q∈C.offers e→(∑ τ,|(C.degreeGateParameterBody τ (Z τ) (Y τ) h e q).d a|)
        ≤(B/h)*(2*M+4*N+K)) := by
  intro C H A hCount hBase hZ hZo hY
  have ha₀ : 0≤a := ha.1
  let k (e : CutEdge g) (q τ : CutFace T) : ℝ := if degreeGateAttenuated e.1 q.1 τ.1 then 1 else 0
  have hk (e : CutEdge g) (q τ : CutFace T) : 0≤k e q τ ∧ a*k e q τ≤1 := by
    unfold k
    split_ifs <;> simp [ha.2]
  have hkCol (e : CutEdge g) (q : CutFace T) (hq : q∈C.offers e) : (∑ τ,k e q τ)≤K := by
    refine (degree_gate_physical_signed_gate_column g T hw e q hq).trans ?_
    have hl := (div_le_iff₀ hh).mp (hCount (C.left e q))
    have hr := (div_le_iff₀ hh).mp (hCount (C.right e q))
    linarith only [hl,hr,hKg]
  have hBoth (e : CutEdge g) (q : CutFace T) (hq : q∈C.offers e) (i : CutEdge g)
      (hi : i∈[e,C.left e q,C.right e q]) : (∑ τ,|(Y τ i q).d a|)≤N ∧ ∀ τ,|(Y τ i q).d a|≤n ∧ (Y τ i q).v a≤1/2 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with (rfl|rfl|rfl)
    · exact hY _ q hq
    · exact hY _ q (H e q hq).1
    · exact hY _ q (H e q hq).2
  constructor
  · intro e
    have heq (τ : CutFace T) : A (fun r=>(Z τ r).d a) e =
        (∑ q∈C.offers e,((Z τ (C.left e q)).d a+(Z τ (C.right e q)).d a))/h := by
      unfold A
      rw [PrivateIncidence.transition_apply,degree_gate_incidence_sum]
      change (∑ q∈(C.offers e).attach,((Z τ (C.left e q.1)).d a+(Z τ (C.right e q.1)).d a))/h = _
      rw [Finset.sum_attach (C.offers e) (fun q=>(Z τ (C.left e q)).d a+(Z τ (C.right e q)).d a)]
    simp_rw [heq]
    refine (degree_gate_signed_mixed_catalog_first_resource C Z Y (k e) a h B D K M N m n
      ha.1 hh hB hD hm hn e (fun τ q hq=>degree_gate_physical_weight_is_affine g T hw τ e q hq)
      (fun q _ τ=>hk e q τ) (hkCol e)
      (fun τ q hq=>⟨(hBase τ e q hq).1,(hBase τ e q hq).2.1⟩)
      hZ hZo (hBoth e)).trans ?_
    exact mul_le_mul_of_nonneg_right (hCount e) (by positivity)
  · intro e q hq
    exact degree_gate_signed_mixed_catalog_first_hit C Z Y (k e q) a h B K M N n
      ha.1 hh hB hn e q (fun τ=>degree_gate_physical_weight_is_affine g T hw τ e q hq)
      (hk e q) (hkCol e q hq) (fun τ=>(hBase τ e q hq).2.2) hZ
      (fun i hi=>hBoth e q hq i (List.mem_cons_of_mem _ hi))

end
end JSP960.BookPrivateCavity
