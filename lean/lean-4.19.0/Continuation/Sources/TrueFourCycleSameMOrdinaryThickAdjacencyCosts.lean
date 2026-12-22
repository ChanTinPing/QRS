module

public import TrueFourCycleSameMOrdinaryThickRescale
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedPhysicalJumpActual
@[expose] public section

/-! Source-only raw adjacency Taylor cost of a genuine accepted step:
three physical deletions and one deterministic exact-grid center
change, on the same pre-state support. -/
namespace JSP960.TrueFourCycle
open Finset Real JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookJointSurvival
open scoped Classical BigOperators
noncomputable section

theorem ordinary_thick_ordered_deleted_mass (n : ℕ) (G : Graph) (t : Offer) (ht : Eligible G t)
    (hG : ∀ e∈G,e.1<e.2 ∧ e.2<n) :
    ordinaryEdgeMass (ordinaryThickDeleted n t)=6 := by
  let f (e : Edge) : ℝ := if e∈t.edges then 1 else 0
  have hPoint (i j : Fin n) : ordinaryThickDeleted n t i j =
      if i≠j ∧ canonicalEdge i.val j.val∈G then f (canonicalEdge i.val j.val) else 0 := by
    by_cases h : i=j
    · simp [ordinaryThickDeleted,h]
    · by_cases he : canonicalEdge i.val j.val∈t.edges
      · have hG : canonicalEdge i.val j.val∈G := (eligible_iff_edges.mp ht) _ he
        simp [ordinaryThickDeleted,f,h,he,hG]
      · simp [ordinaryThickDeleted,f,h,he]
  have hSum : (∑ e∈G.toFinset,f e)=3 := by
    have hFilter : G.toFinset.filter (fun e=>e∈t.edges)=t.edges.toFinset := by
      ext e
      simp only [mem_filter,List.mem_toFinset]
      exact ⟨And.right,fun he=>⟨(eligible_iff_edges.mp ht) e he,he⟩⟩
    unfold f
    rw [←sum_filter,hFilter,sum_const,nsmul_eq_mul,mul_one,degree_gate_offer_card]
    norm_num
  have H := ordinary_unordered_physical_edge_sum n G hG f
  rw [hSum] at H
  unfold ordinaryEdgeMass
  simp_rw [hPoint]
  linarith only [H]

theorem ordinary_thick_actual_step_costs (n : ℕ) (G : Graph) (t : Offer)
    (hNo : G.Nodup) (hG : ∀ e∈G,e.1<e.2 ∧ e.2<n) (ht : Eligible G t)
    (p δ : ℝ) (hp : p∈Set.Icc 0 (1:ℝ)) (hδ : δ∈Set.Icc 0 p)
    (hδC : δ*(n:ℝ)^2≤12) :
    let d := (n:ℝ)*p
    let h := (n:ℝ)*p^2
    let W : Fin n→Fin n→ℝ := prefixAdjacency G
    let A := signedCenter W p
    let B : Fin n→Fin n→ℝ := signedCenter (prefixAdjacency (removeOffer G t)) (p-δ)
    1≤d → 1≤h →
    (∀ i,∑ j,W i j≤3*d) →
    (∀ i j,i≠j → signedSquare W i j≤2*h) →
    |signedC4 B-signedC4 A-ordinaryThickDifferential A (fun i j=>B i j-A i j)|≤4096*h ∧
    |signedC4 B-signedC4 A|≤4096*d*h := by
  intro d h W A B hd hh hRow hCode
  let S (i j : Fin n) := W i j+p
  let E (i j : Fin n) := B i j-A i j
  have hW (i j : Fin n) : 0≤W i j ∧ W i j≤1 := by
    unfold W prefixAdjacency
    split <;> norm_num
  have hSub (i j : Fin n) : prefixAdjacency (removeOffer G t) i j≤W i j := by
    unfold W prefixAdjacency
    by_cases H : i≠j ∧ canonicalEdge i.val j.val∈removeOffer G t
    · simp only [ite_eq_left H,ite_eq_left (show i≠j ∧ canonicalEdge i.val j.val∈G from
        ⟨H.1,mem_of_mem_remove H.2⟩),le_rfl]
    · simp only [ite_eq_right H]
      split <;> norm_num
  have hA (i j : Fin n) : |A i j|≤S i j := by
    by_cases hij : i=j
    · simp only [A,signedCenter,ite_eq_left hij,sub_self,sub_zero,abs_of_nonneg (hW i j).1,S]
      exact le_add_of_nonneg_right hp.1
    · unfold A signedCenter
      rw [ite_eq_right hij,sub_zero]
      exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (hW i j).1,abs_of_nonneg hp.1])
  have hAfter (i j : Fin n) : |B i j|≤S i j := by
    have H : 0≤prefixAdjacency (removeOffer G t) i j := (by unfold prefixAdjacency; split <;> norm_num)
    by_cases hij : i=j
    · simp only [B,signedCenter,ite_eq_left hij,sub_self,sub_zero,abs_of_nonneg H,S]
      exact (hSub i j).trans (le_add_of_nonneg_right hp.1)
    · unfold B signedCenter
      rw [ite_eq_right hij,sub_zero]
      exact (abs_sub _ _).trans (by
        rw [abs_of_nonneg H,abs_of_nonneg (sub_nonneg.mpr hδ.2)]
        exact add_le_add (hSub i j) (sub_le_self _ hδ.1))
  have hStep (i j : Fin n) :
      E i j=δ*ordinaryThickOffDiag (Fin n) i j-ordinaryThickDeleted n t i j :=
    ordinary_thick_adjacency_step n G t hNo ht p δ i j
  have hDiag (i : Fin n) : E i i=0 := by simp [hStep,ordinaryThickOffDiag,ordinaryThickDeleted]
  have hSym (i j : Fin n) : E i j=E j i := by
    by_cases hij : i=j
    · subst j
      rfl
    · rw [hStep,hStep]
      simp [ordinaryThickOffDiag,ordinaryThickDeleted,hij,Ne.symm hij,ordinary_canonical_edge_comm i.val j.val]
  have hMass : ordinaryEdgeMass (fun i j=>|E i j|)≤18 := by
    have hPt (i j : Fin n) : |E i j|≤δ+ordinaryThickDeleted n t i j := by
      rw [hStep]
      have ha : |δ*ordinaryThickOffDiag (Fin n) i j|≤δ := by
        unfold ordinaryThickOffDiag
        split
        · simp [hδ.1]
        · simp [abs_of_nonneg hδ.1]
      have hb : 0≤ordinaryThickDeleted n t i j := by unfold ordinaryThickDeleted; split <;> norm_num
      exact (abs_sub _ _).trans (add_le_add ha ((abs_of_nonneg hb).le))
    have H := sum_le_sum (fun i (_ : i∈(Finset.univ : Finset (Fin n)))=>
      sum_le_sum (fun j (_ : j∈(Finset.univ : Finset (Fin n)))=>hPt i j))
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at H
    have hDel := ordinary_thick_ordered_deleted_mass n G t ht hG
    unfold ordinaryEdgeMass at hDel ⊢
    nlinarith only [H,hδC,hDel]
  obtain ⟨hSrow,hSoff,hSpair⟩ := ordinary_supported_envelope_rows W 1 p (3*d) (2*h)
    (by norm_num) hp.1 hW (prefixAdjacency_symm G) hRow hCode
  have hR (i : Fin n) : ∑ j,S i j≤4*d := by
    have H := hSrow i
    simp only [one_mul,Fintype.card_fin] at H
    exact H.trans_eq (by unfold d; ring)
  have hOff (i j : Fin n) (hij : i≠j) : ∑ a,S i a*S a j≤9*h := by
    have H := hSoff i j hij
    simp only [one_mul,one_pow,Fintype.card_fin] at H
    exact H.trans_eq (by unfold d h; ring)
  have hPair (a b c d : Fin n) : S b c*S d a≤9*h := by
    have H := hSpair a b c d
    have hh' : (1+p)^2≤(1+1)^2 :=
      pow_le_pow_left₀ (by linarith [hp.1]) (by linarith [hp.2]) 2
    have h4 : (1+1:ℝ)^2≤9*h := by nlinarith only [hh]
    exact (by simpa only [S,one_mul] using H : S b c*S d a≤(1+p)^2).trans (hh'.trans h4)
  have hL : 0≤ordinaryEdgeMass (fun i j=>|E i j|) :=
    sum_nonneg fun i _=>sum_nonneg fun j _=>abs_nonneg _
  have hL2 := pow_le_pow_left₀ hL hMass 2
  have hT := ordinaryC4_distinct_Taylor A B S hA hAfter hDiag hSym (9*h) (by linarith)
    (fun i j hij=>hOff j i hij.symm) hPair
  have hJ := ordinary_distinct_c4_jump_budget A B S hA hAfter hDiag hSym (4*d) (9*h)
    (by linarith) (by linarith) hR hOff hPair
  dsimp only at hT hJ
  have HH := mul_le_mul_of_nonneg_left hL2 (show 0≤(3/4:ℝ)*(9*h) by positivity)
  have HA := mul_le_mul_of_nonneg_left hMass (show 0≤(1/2:ℝ)*(4*d)*(9*h) by positivity)
  have Hdh : h≤d*h := le_mul_of_one_le_left (by linarith) hd
  unfold ordinaryThickDifferential
  exact ⟨by nlinarith only [hT,HH,hh],by nlinarith only [hJ,HA,HH,Hdh,hh]⟩

#print axioms ordinary_thick_ordered_deleted_mass
#print axioms ordinary_thick_actual_step_costs
end
end JSP960.TrueFourCycle
