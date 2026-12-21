module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedMixedHigherHit
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedMixedHigherResource
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedPhysicalColumnK
@[expose] public section

namespace JSP960.BookPrivateCavity
open Set Finset JSP960.BookJointSurvival JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

theorem degree_gate_physical_mixed_second_source (g : Graph) (T : Finset Offer)
    (hw : ∀ q∈T,Eligible g q)
    (Z : CutFace T→CutEdge g→DegreeGateParameterJet) (Y : CutFace T→CutEdge g→CutFace T→DegreeGateParameterJet)
    (a h B D G K M₁ N₁ m₁ n₁ M₂ N₂ m₂ n₂ : ℝ) (ha : a∈Icc (0:ℝ) 1) (hh : 0<h)
    (hB : 0≤B) (hD : 0≤D) (_hG : 0≤G) (hK : 0≤K) 
    (hm₁ : 0≤m₁) (hn₁ : 0≤n₁) (hm₂ : 0≤m₂) (hn₂ : 0≤n₂) (hM₁ : 0≤M₁) (hN₁ : 0≤N₁) (hTopM : 0≤M₂) (hTopN : 0≤N₂) (hKg : 2*G*h≤K) :
    let C := physicalCatalog g T hw
    let H := degree_gate_physical_catalog_incident g T hw
    let A := (C.degreeGateIncidence H).transition h
    (∀ e,((C.offers e).card:ℝ)/h≤G)→
    (∀ τ e q,q∈C.offers e→
      |Real.exp ((C.degreeGateParameterFaceExponent (Z τ) (Y τ) e q).v a)|≤B ∧
      |Real.exp ((C.degreeGateParameterFaceExponent (Z τ) (Y τ) e q).v a)-1|≤D ∧
      |Real.exp ((C.degreeGateParameterBranchExponent (Z τ) (Y τ) e q).v a)|≤B)→
    (∀ e,(∑ τ,|(Z τ e).d a|)≤M₁ ∧ (∑ τ,|(Z τ e).dd a|)≤M₂)→(∀ τ e,|(Z τ e).d a|≤m₁ ∧ |(Z τ e).dd a|≤m₂)→
    (∀ e q,q∈C.offers e→(∑ τ,|(Y τ e q).d a|)≤N₁ ∧ (∑ τ,|(Y τ e q).dd a|)≤N₂ ∧ ∀ τ,(Y τ e q).v a≤1/2 ∧ |(Y τ e q).d a|≤n₁ ∧ |(Y τ e q).dd a|≤n₂)→
    (∀ e,(∑ τ,|(C.degreeGateParameterLogForce τ (Z τ) (Y τ) h e).dd a+
        A (fun r=>(Z τ r).dd a) e|)≤G*(2*D*M₂+2*m₂*a*B*K+6*B*N₂+B*(12*n₁*N₁+((2*m₁+6*n₁)*(2*M₁+6*N₁)+2*(2*m₁+6*n₁)*K)))) ∧
    (∀ e q,q∈C.offers e→(∑ τ,|(C.degreeGateParameterBody τ (Z τ) (Y τ) h e q).dd a|)
        ≤(B/h)*(2*M₂+4*N₂+8*n₁*N₁+(2*m₁+4*n₁)*(2*M₁+4*N₁)+2*(2*m₁+4*n₁)*K)) := by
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
      (hi : i∈[e,C.left e q,C.right e q]) : (∑ τ,|(Y τ i q).d a|)≤N₁ ∧ (∑ τ,|(Y τ i q).dd a|)≤N₂ ∧ ∀ τ,(Y τ i q).v a≤1/2 ∧ |(Y τ i q).d a|≤n₁ ∧ |(Y τ i q).dd a|≤n₂ := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with (rfl|rfl|rfl)
    · exact hY _ q hq
    · exact hY _ q (H e q hq).1
    · exact hY _ q (H e q hq).2
  constructor
  · intro e
    have heq (τ : CutFace T) : A (fun r=>(Z τ r).dd a) e =
        (∑ q∈C.offers e,((Z τ (C.left e q)).dd a+(Z τ (C.right e q)).dd a))/h := by
      unfold A
      rw [PrivateIncidence.transition_apply,degree_gate_incidence_sum]
      change (∑ q∈(C.offers e).attach,((Z τ (C.left e q.1)).dd a+(Z τ (C.right e q.1)).dd a))/h = _
      rw [Finset.sum_attach (C.offers e) (fun q=>(Z τ (C.left e q)).dd a+(Z τ (C.right e q)).dd a)]
    simp_rw [heq]
    refine (degree_gate_signed_mixed_catalog_second_resource C Z Y (k e) a h B D K M₁ N₁ M₂ N₂ m₁ n₁ m₂ n₂
      ha.1 hh hB hD hm₁ hm₂ hn₁ hn₂ e (fun τ q hq=>degree_gate_physical_weight_is_affine g T hw τ e q hq)
      (fun q _ τ=>hk e q τ) (hkCol e)
      (fun τ q hq=>⟨(hBase τ e q hq).1,(hBase τ e q hq).2.1⟩)
      hZo hZ (fun q hq i hi=>(hBoth e q hq i hi).2.2) (fun q hq i hi=>⟨(hBoth e q hq i hi).1,(hBoth e q hq i hi).2.1⟩)).trans ?_
    exact mul_le_mul_of_nonneg_right (hCount e) (by positivity)
  · intro e q hq
    exact degree_gate_signed_mixed_catalog_second_hit C Z Y (k e q) a h B K m₁ n₁ n₂ M₁ M₂ N₁ N₂ ha.1 hh hB hm₁ hn₁ hn₂
      e q (fun τ=>degree_gate_physical_weight_is_affine g T hw τ e q hq)
      (hk e q) (hkCol e q hq) (fun τ=>(hBase τ e q hq).2.2) (fun τ i=>(hZo τ i).1) hZ
      (fun i hi=>hBoth e q hq i (List.mem_cons_of_mem _ hi))

theorem degree_gate_physical_mixed_third_source (g : Graph) (T : Finset Offer)
    (hw : ∀ q∈T,Eligible g q)
    (Z : CutFace T→CutEdge g→DegreeGateParameterJet) (Y : CutFace T→CutEdge g→CutFace T→DegreeGateParameterJet)
    (a h B D G K M₁ N₁ m₁ n₁ M₂ N₂ m₂ n₂ M₃ N₃ m₃ n₃ : ℝ) (ha : a∈Icc (0:ℝ) 1) (hh : 0<h)
    (hB : 0≤B) (hD : 0≤D) (_hG : 0≤G) (hK : 0≤K) 
    (hm₁ : 0≤m₁) (hn₁ : 0≤n₁) (hm₂ : 0≤m₂) (hn₂ : 0≤n₂) (hm₃ : 0≤m₃) (hn₃ : 0≤n₃) (hM₁ : 0≤M₁) (hN₁ : 0≤N₁) (hM₂ : 0≤M₂) (hN₂ : 0≤N₂) (hTopM : 0≤M₃) (hTopN : 0≤N₃) (hKg : 2*G*h≤K) :
    let C := physicalCatalog g T hw
    let H := degree_gate_physical_catalog_incident g T hw
    let A := (C.degreeGateIncidence H).transition h
    (∀ e,((C.offers e).card:ℝ)/h≤G)→
    (∀ τ e q,q∈C.offers e→
      |Real.exp ((C.degreeGateParameterFaceExponent (Z τ) (Y τ) e q).v a)|≤B ∧
      |Real.exp ((C.degreeGateParameterFaceExponent (Z τ) (Y τ) e q).v a)-1|≤D ∧
      |Real.exp ((C.degreeGateParameterBranchExponent (Z τ) (Y τ) e q).v a)|≤B)→
    (∀ e,(∑ τ,|(Z τ e).d a|)≤M₁ ∧ (∑ τ,|(Z τ e).dd a|)≤M₂ ∧ (∑ τ,|(Z τ e).ddd a|)≤M₃)→(∀ τ e,|(Z τ e).d a|≤m₁ ∧ |(Z τ e).dd a|≤m₂ ∧ |(Z τ e).ddd a|≤m₃)→
    (∀ e q,q∈C.offers e→(∑ τ,|(Y τ e q).d a|)≤N₁ ∧ (∑ τ,|(Y τ e q).dd a|)≤N₂ ∧ (∑ τ,|(Y τ e q).ddd a|)≤N₃ ∧ ∀ τ,(Y τ e q).v a≤1/2 ∧ |(Y τ e q).d a|≤n₁ ∧ |(Y τ e q).dd a|≤n₂ ∧ |(Y τ e q).ddd a|≤n₃)→
    (∀ e,(∑ τ,|(C.degreeGateParameterLogForce τ (Z τ) (Y τ) h e).ddd a+
        A (fun r=>(Z τ r).ddd a) e|)≤G*(2*D*M₃+2*m₃*a*B*K+6*B*N₃+B*(3*(12*n₁*N₂+16*n₁^2*N₁)+(3*(2*m₁+6*n₁)*(2*M₂+6*N₂+12*n₁*N₁)+(2*m₁+6*n₁)^2*(2*M₁+6*N₁)+3*((2*m₂+6*n₂+12*n₁^2)+(2*m₁+6*n₁)^2)*K)))) ∧
    (∀ e q,q∈C.offers e→(∑ τ,|(C.degreeGateParameterBody τ (Z τ) (Y τ) h e q).ddd a|)
        ≤(B/h)*(2*M₃+4*N₃+24*n₁*N₂+32*n₁^2*N₁+3*(2*m₁+4*n₁)*(2*M₂+4*N₂+8*n₁*N₁)+(2*m₁+4*n₁)^2*(2*M₁+4*N₁)+3*((2*m₂+4*n₂+8*n₁^2)+(2*m₁+4*n₁)^2)*K)) := by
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
      (hi : i∈[e,C.left e q,C.right e q]) : (∑ τ,|(Y τ i q).d a|)≤N₁ ∧ (∑ τ,|(Y τ i q).dd a|)≤N₂ ∧ (∑ τ,|(Y τ i q).ddd a|)≤N₃ ∧ ∀ τ,(Y τ i q).v a≤1/2 ∧ |(Y τ i q).d a|≤n₁ ∧ |(Y τ i q).dd a|≤n₂ ∧ |(Y τ i q).ddd a|≤n₃ := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with (rfl|rfl|rfl)
    · exact hY _ q hq
    · exact hY _ q (H e q hq).1
    · exact hY _ q (H e q hq).2
  constructor
  · intro e
    have heq (τ : CutFace T) : A (fun r=>(Z τ r).ddd a) e =
        (∑ q∈C.offers e,((Z τ (C.left e q)).ddd a+(Z τ (C.right e q)).ddd a))/h := by
      unfold A
      rw [PrivateIncidence.transition_apply,degree_gate_incidence_sum]
      change (∑ q∈(C.offers e).attach,((Z τ (C.left e q.1)).ddd a+(Z τ (C.right e q.1)).ddd a))/h = _
      rw [Finset.sum_attach (C.offers e) (fun q=>(Z τ (C.left e q)).ddd a+(Z τ (C.right e q)).ddd a)]
    simp_rw [heq]
    refine (degree_gate_signed_mixed_catalog_third_resource C Z Y (k e) a h B D K M₁ N₁ M₂ N₂ m₁ n₁ m₂ n₂ M₃ N₃ m₃ n₃
      ha.1 hh hB hD hm₁ hm₂ hm₃ hn₁ hn₂ hn₃ e (fun τ q hq=>degree_gate_physical_weight_is_affine g T hw τ e q hq)
      (fun q _ τ=>hk e q τ) (hkCol e)
      (fun τ q hq=>⟨(hBase τ e q hq).1,(hBase τ e q hq).2.1⟩)
      hZo hZ (fun q hq i hi=>(hBoth e q hq i hi).2.2.2) (fun q hq i hi=>⟨(hBoth e q hq i hi).1,(hBoth e q hq i hi).2.1,(hBoth e q hq i hi).2.2.1⟩)).trans ?_
    exact mul_le_mul_of_nonneg_right (hCount e) (by positivity)
  · intro e q hq
    exact degree_gate_signed_mixed_catalog_third_hit C Z Y (k e q) a h B K m₁ m₂ n₁ n₂ n₃ M₁ M₂ M₃ N₁ N₂ N₃ ha.1 hh hB hm₁ hm₂ hn₁ hn₂ hn₃
      e q (fun τ=>degree_gate_physical_weight_is_affine g T hw τ e q hq)
      (hk e q) (hkCol e q hq) (fun τ=>(hBase τ e q hq).2.2) (fun τ i=>⟨(hZo τ i).1,(hZo τ i).2.1⟩) hZ
      (fun i hi=>hBoth e q hq i (List.mem_cons_of_mem _ hi))

end
end JSP960.BookPrivateCavity
