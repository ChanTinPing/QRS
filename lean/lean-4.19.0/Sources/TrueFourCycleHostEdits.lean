module

public import TrueFourCycleLipschitz
public import Mathlib.Data.Sym.Sym2
@[expose] public section

/-! The edit estimate lives on one common host. Its deterministic
proof deletes to the intersection before adding, so every
intermediate graph remains a true host subgraph. -/
namespace JSP960.TrueFourCycle
open JSP960.BookPrivateCavity.SameM
open scoped BigOperators
noncomputable section

theorem finite_common_host_edit_bound {E : Type*} [DecidableEq E]
    (host : Finset E) (f : Finset E → ℝ) (L : ℝ)
    (hOne : ∀ G ⊆ host, ∀ e ∈ host, e ∉ G → |f (insert e G)-f G| ≤ L)
    (G K : Finset E) (hG : G ⊆ host) (hK : K ⊆ host) :
    |f G-f K| ≤ L*((G \ K).card+(K \ G).card:ℕ) := by
  have hGrow (M U : Finset E) (hM : M ⊆ host) (hU : U ⊆ host) (hD : Disjoint M U) :
      |f (M ∪ U)-f M| ≤ L*(U.card:ℝ) := by
    induction U using Finset.induction_on with
    | empty => simp
    | @insert e U he ih =>
      have heH : e ∈ host := hU (Finset.mem_insert_self _ _)
      have hU' : U ⊆ host := (Finset.subset_insert _ _).trans hU
      have hD' : Disjoint M U := Finset.disjoint_left.mpr
        (fun x hx hxu => Finset.disjoint_left.mp hD hx (Finset.mem_insert_of_mem hxu))
      have heM : e ∉ M := fun hh => Finset.disjoint_left.mp hD hh (Finset.mem_insert_self _ _)
      have heN : e ∉ M ∪ U := fun hh => (Finset.mem_union.mp hh).elim heM he
      have hEq : M ∪ insert e U = insert e (M ∪ U) := by
        ext x
        simp only [Finset.mem_union,Finset.mem_insert]
        tauto
      rw [hEq,Finset.card_insert_of_notMem he,Nat.cast_add,Nat.cast_one,
        show f (insert e (M∪U))-f M =
          (f (insert e (M∪U))-f (M∪U))+(f (M∪U)-f M) by ring]
      exact ((abs_add_le _ _).trans (add_le_add (hOne _ (Finset.union_subset hM hU') _ heH heN)
        (ih hU' hD'))).trans_eq (by ring)
  let M := G ∩ K
  have hM : M ⊆ host := Finset.inter_subset_left.trans hG
  have hDisG : Disjoint M (G \ K) := by
    apply Finset.disjoint_left.mpr
    intro e he hN
    exact (Finset.mem_sdiff.mp hN).2 (Finset.mem_inter.mp he).2
  have hDisK : Disjoint M (K \ G) := by
    apply Finset.disjoint_left.mpr
    intro e he hN
    exact (Finset.mem_sdiff.mp hN).2 (Finset.mem_inter.mp he).1
  have hMG : M ∪ (G \ K) = G := by
    ext e
    simp only [M,Finset.mem_union,Finset.mem_inter,Finset.mem_sdiff]
    tauto
  have hMK : M ∪ (K \ G) = K := by
    ext e
    simp only [M,Finset.mem_union,Finset.mem_inter,Finset.mem_sdiff]
    tauto
  have h₁ := hGrow M (G \ K) hM (Finset.sdiff_subset.trans hG) hDisG
  have h₂ := hGrow M (K \ G) hM (Finset.sdiff_subset.trans hK) hDisK
  rw [hMG] at h₁
  rw [hMK,abs_sub_comm] at h₂
  rw [show f G-f K = (f G-f M)+(f M-f K) by ring]
  exact ((abs_add_le _ _).trans (add_le_add h₁ h₂)).trans_eq (by push_cast; ring)

variable {V : Type*} [Fintype V] [DecidableEq V]

def terminalEdgeMask (G : Finset (Sym2 V)) (a b : V) : Bool :=
  decide (Sym2.mk a b ∈ G)

def hostC4Envelope (H : Finset (Sym2 V)) (p : ℝ) (a b : V) : ℝ :=
  if a=b then 0 else (if terminalEdgeMask H a b then 1 else 0)+p

omit [Fintype V] in
theorem host_centered_adjacency_bound (H G : Finset (Sym2 V)) (hG : G ⊆ H)
    {p : ℝ} (hp : 0 ≤ p) (a b : V) :
    |centeredAdjacency (terminalEdgeMask G) p a b| ≤ hostC4Envelope H p a b := by
  by_cases h : a=b
  · simp [h,hostC4Envelope]
  · by_cases hge : Sym2.mk a b ∈ G
    · have hhe := hG hge
      simp [centeredAdjacency,hostC4Envelope,terminalEdgeMask,h,hge,hhe,abs_le]
      constructor <;> linarith
    · simp [centeredAdjacency,hostC4Envelope,terminalEdgeMask,h,hge,abs_neg,abs_of_nonneg hp]
      positivity

omit [Fintype V] in
theorem host_signed_insert_diff (G : Finset (Sym2 V)) {p : ℝ} (u v a b : V) :
    |centeredAdjacency (terminalEdgeMask (insert (Sym2.mk u v) G)) p a b -
      centeredAdjacency (terminalEdgeMask G) p a b| ≤ wrapRimIndicator u v a b := by
  by_cases hA : a=b
  · simp only [hA,centeredAdjacency_diag,sub_self,abs_zero]
    unfold wrapRimIndicator
    split
    · norm_num
    · split <;> norm_num
  by_cases hE : Sym2.mk a b = Sym2.mk u v
  · have hR : wrapRimIndicator u v a b = 1 := by
      rcases Sym2.eq_iff.mp hE with h|h
      · simp only [wrapRimIndicator,ite_eq_left h]
      · by_cases h' : a=u ∧ b=v
        · simp only [wrapRimIndicator,ite_eq_left h']
        · simp only [wrapRimIndicator,ite_eq_right h',ite_eq_left h]
    rw [hR]
    by_cases hG : Sym2.mk u v ∈ G <;>
      simp [centeredAdjacency,terminalEdgeMask,hA,hE,hG,Finset.mem_insert]
  · have hR : wrapRimIndicator u v a b = 0 := by
      have h1 : ¬(a=u ∧ b=v) := fun h => hE (Sym2.eq_iff.mpr (Or.inl h))
      have h2 : ¬(a=v ∧ b=u) := fun h => hE (Sym2.eq_iff.mpr (Or.inr h))
      simp only [wrapRimIndicator,ite_eq_right h1,ite_eq_right h2]
    rw [hR]
    simp [terminalEdgeMask,centeredAdjacency,hA,hE,Finset.mem_insert]

theorem actual_handoff_c4_edit_bound (H G G' : Finset (Sym2 V))
    (hG : G ⊆ H) (hG' : G' ⊆ H) {p L : ℝ} (hp : 0 ≤ p)
    (hL : ∀ u v, Sym2.mk u v ∈ H →
      (walk3Entry (hostC4Envelope H p) u v+walk3Entry (hostC4Envelope H p) v u)/2 ≤ L) :
    |signedC4 (centeredAdjacency (terminalEdgeMask G) p)-
      signedC4 (centeredAdjacency (terminalEdgeMask G') p)| ≤
      L*((G \ G').card+(G' \ G).card:ℕ) := by
  apply finite_common_host_edit_bound H
    (fun K => signedC4 (centeredAdjacency (terminalEdgeMask K) p)) L _ G G' hG hG'
  intro F hF e he heN
  obtain ⟨u,v,rfl⟩ : ∃ u v, e = Sym2.mk u v := by
    induction e using Sym2.ind with
    | mk u v => exact ⟨u,v,rfl⟩
  have hF' : insert (Sym2.mk u v) F ⊆ H := Finset.insert_subset_iff.mpr ⟨he,hF⟩
  have hS (a b : V) : 0 ≤ hostC4Envelope H p a b := by
    unfold hostC4Envelope
    split <;> positivity
  exact (one_edit_signed_c4_lipschitz _ _ _ u v hS
    (host_centered_adjacency_bound H _ hF' hp) (host_centered_adjacency_bound H _ hF hp)
    (host_signed_insert_diff F u v)).trans (hL u v he)

theorem actual_handoff_c4_edit_bound_rows
    (H G G' : Finset (Sym2 V)) (hG : G ⊆ H) (hG' : G' ⊆ H)
    {p Δ Q : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hΔ : 0 ≤ Δ) (hQ : 0 ≤ Q)
    (hDegrees : ∀ a, observedDegree (terminalEdgeMask H) a ≤ Δ)
    (hCodeg : ∀ a v, a ≠ v →
      (∑ b, edgeWeight (terminalEdgeMask H) a b*edgeWeight (terminalEdgeMask H) b v) ≤ Q) :
    let R := Δ+(Fintype.card V:ℝ)*p
    let K := Q+2*Δ*p+(Fintype.card V:ℝ)*p^2
    |signedC4 (centeredAdjacency (terminalEdgeMask G) p)-
      signedC4 (centeredAdjacency (terminalEdgeMask G') p)| ≤
      (R*(K+4))*((G \ G').card+(G' \ G).card:ℕ) := by
  intro R K
  let A := edgeWeight (terminalEdgeMask H)
  let S := hostC4Envelope H p
  have hA (a b : V) : 0 ≤ A a b := by
    unfold A edgeWeight
    split <;> norm_num
  have hA1 (a b : V) : A a b ≤ 1 := by
    unfold A edgeWeight
    split <;> norm_num
  have hSymA (a b : V) : A a b = A b a := by
    have hMask : terminalEdgeMask H a b = terminalEdgeMask H b a :=
      congrArg (fun e => decide (e ∈ H)) Sym2.eq_swap
    simp only [A,edgeWeight,hMask]
  have hS (a b : V) : 0 ≤ S a b := by
    unfold S hostC4Envelope
    split
    · exact le_rfl
    · exact add_nonneg (hA _ _) hp
  have hSP (a b : V) : S a b ≤ A a b+p := by
    unfold S hostC4Envelope
    split
    · exact add_nonneg (hA _ _) hp
    · exact le_rfl
  have hS2 (a b : V) : S a b ≤ 2 := (hSP a b).trans (by linarith [hA1 a b])
  have hSymS (a b : V) : S a b = S b a := by
    change (if a=b then (0:ℝ) else A a b+p) = if b=a then 0 else A b a+p
    by_cases he : a=b
    · simp [he]
    · simp only [ite_eq_right he,ite_eq_right (Ne.symm he),hSymA a b]
  have hD (a : V) : (∑ b, A a b) ≤ Δ := hDegrees a
  have hRow (a : V) : (∑ b,S a b) ≤ R := by
    calc
      _ ≤ ∑ b,(A a b+p) := Finset.sum_le_sum fun b _ => hSP a b
      _ = (∑ b,A a b)+(Fintype.card V:ℝ)*p := by
        rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      _ ≤ R := add_le_add_left (hD a) _
  have hDiag (a : V) : (∑ b, S a b*S b a) ≤ 2*R := by
    calc
      _ ≤ ∑ b,2*S b a := Finset.sum_le_sum fun b _ =>
        mul_le_mul_of_nonneg_right (hS2 _ _) (hS _ _)
      _ = 2*(∑ b,S a b) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun b _ => congrArg (fun r : ℝ => 2*r) (hSymS b a))
      _ ≤ _ := mul_le_mul_of_nonneg_left (hRow a) (by norm_num)
  have hOff (a v : V) (hn : a ≠ v) : (∑ b,S a b*S b v) ≤ K := by
    calc
      _ ≤ ∑ b,(A a b+p)*(A b v+p) := Finset.sum_le_sum fun b _ =>
        mul_le_mul (hSP _ _) (hSP _ _) (hS _ _) (add_nonneg (hA _ _) hp)
      _ = (∑ b,A a b*A b v) + p*(∑ b,A a b) + p*(∑ b,A v b) +
          (Fintype.card V:ℝ)*p^2 := by
        simp_rw [add_mul,mul_add,Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_const,
          Finset.card_univ,nsmul_eq_mul]
        rw [show ∑ b, A a b*p = ∑ b, p*A a b from Finset.sum_congr rfl fun _ _ => mul_comm _ _]
        have he : (∑ b,p*A b v) = ∑ b,p*A v b := by
          apply Finset.sum_congr rfl
          intro b _
          rw [hSymA b v]
        rw [he,pow_two]
        ring
      _ ≤ K := by
        have hA := hCodeg a v hn
        have hB := mul_le_mul_of_nonneg_left (hD a) hp
        have hC := mul_le_mul_of_nonneg_left (hD v) hp
        unfold K
        nlinarith only [hA,hB,hC]
  have hR : 0 ≤ R := add_nonneg hΔ (by positivity)
  have hK : 0 ≤ K := by unfold K; positivity
  have hWalk (a v : V) : walk3Entry S a v ≤ R*(K+4) := by
    have hw := walk3_entry_from_handoff_bounds S hS a v R K (2*R) 2 hK
      (by positivity) (hRow a) (hS2 a v) (fun b hb => hOff b v hb) (hDiag v)
    exact hw.trans_eq (by ring)
  apply actual_handoff_c4_edit_bound H G G' hG hG' hp
  intro u v _
  change (walk3Entry S u v+walk3Entry S v u)/2 ≤ R*(K+4)
  exact (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    ((add_le_add (hWalk u v) (hWalk v u)).trans_eq (by ring))

end
end JSP960.TrueFourCycle
