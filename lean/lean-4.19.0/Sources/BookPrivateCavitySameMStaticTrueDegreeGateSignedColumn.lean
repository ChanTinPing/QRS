module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedMiddleBound
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped BigOperators Classical
noncomputable section

theorem degree_gate_walk2_offdiag (N K : ℕ) (G : Graph) (A : Finset Offer)
    (hA : ∀ t∈A,Eligible G t) (hG : ∀ e∈G,e.1<e.2 ∧ e.2<N)
    (hK : ∀ x y w : ℕ, x<N → y<N → w<N → x≠y → x≠w → y≠w →
      (degreeGateTripleLabelSet N G x y w).card≤K)
    (e f : Edge) (he : e∈G) (hf : f∈G) (hne : e≠f) :
    degreeGateWalk2 G.toFinset A e f≤(K+4:ℕ) := by
  obtain ⟨x,y⟩ := e
  obtain ⟨u,v⟩ := f
  obtain ⟨hxy,hyN⟩ := hG _ he
  obtain ⟨huv,hvN⟩ := hG _ hf
  have hxN := hxy.trans hyN
  have huN := huv.trans hvN
  have hG' (e : Edge) (he : e∈G) := (hG e he).2
  have hC (x y : ℕ) (h : x<y) : canonicalEdge x y=(x,y) := by
    simp [canonicalEdge,min_eq_left h.le,max_eq_right h.le]
  have hComm (x y : ℕ) : canonicalEdge x y=canonicalEdge y x := by
    simp [canonicalEdge,min_comm,max_comm]
  rw [degree_gate_walk2_exact_card]
  apply Nat.cast_le.mpr
  change (degreeGateMiddleRoster G.toFinset A (x,y) (u,v)).card≤K+4
  rw [←hC x y hxy,←hC u v huv]
  have hShared (x y w : ℕ) (hx : x<N) (hy : y<N) (hw : w<N) (hxy : x≠y) (hxw : x≠w) (hyw : y≠w) :
      (degreeGateMiddleRoster G.toFinset A (canonicalEdge x y) (canonicalEdge x w)).card≤K+4 := by
    have H := (degree_gate_middle_shared_card N G A hA hG' G.toFinset x y w hxy hxw hyw).trans
      (Nat.add_le_add_left (hK x y w hx hy hw hxy hxw hyw) 1)
    omega
  by_cases hxu : x=u
  · subst u
    exact hShared x y v hxN hyN hvN hxy.ne huv.ne (fun H=>hne (by simp [H]))
  by_cases hxv : x=v
  · subst v
    rw [hComm u x]
    exact hShared x y u hxN hyN huN hxy.ne huv.ne.symm (by omega)
  by_cases hyu : y=u
  · subst u
    rw [hComm x y]
    exact hShared y x v hyN hxN hvN hxy.ne.symm huv.ne (by omega)
  by_cases hyv : y=v
  · subst v
    rw [hComm x y,hComm u y]
    exact hShared y x u hyN hxN huN hxy.ne.symm huv.ne.symm (fun H=>hne (by simp [H]))
  · exact (degree_gate_middle_disjoint_card G A hA G.toFinset x y u v hxu hxv hyu hyv).trans (by omega)

theorem degree_gate_adj_row_sum (G : Graph) (A : Finset Offer) (hA : ∀ t ∈ A,Eligible G t) (e : Edge) :
    (∑ g∈G.toFinset,degreeGateTriangleAdj A e g) = 2*degreeGateIncDegree A e := by
  classical
  simp only [degree_gate_adj_is_indicator,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  have hF : G.toFinset.filter (degreeGateAdjWitness A e)=degreeGateAdjRoster A e := by
    ext g
    rw [mem_filter,degree_gate_mem_adj_roster]
    exact ⟨fun h => h.2,fun h=>⟨degree_gate_adj_roster_subset G A hA e
      ((degree_gate_mem_adj_roster A e g).mpr h),h⟩⟩
  rw [hF,degree_gate_adj_roster_card,degreeGateIncDegree,Nat.cast_mul,Nat.cast_ofNat]

theorem degree_gate_walk2_nonnegative (R : Finset Edge) (A : Finset Offer) (e f : Edge) :
    0≤degreeGateWalk2 R A e f := by rw [degree_gate_walk2_exact_card]; positivity

theorem degree_gate_walk2_row_sum (G : Graph) (A : Finset Offer)
    (hA : ∀ t∈A,Eligible G t) (e : Edge) (H : ℝ) (hH : 0≤H)
    (hRow : ∀ g∈G,degreeGateIncDegree A g≤H) (he : e∈G) :
    (∑ f∈G.toFinset,degreeGateWalk2 G.toFinset A e f)≤4*H^2 := by
  unfold degreeGateWalk2
  rw [Finset.sum_comm]
  simp only [←Finset.mul_sum,degree_gate_adj_row_sum G A hA]
  calc
    _ ≤ ∑ g∈G.toFinset, (degreeGateTriangleAdj A e g)*(2*H) := by
      apply sum_le_sum
      intro g hg
      have hnon : 0≤degreeGateTriangleAdj A e g := by rw [degree_gate_adj_is_indicator]; split_ifs <;> norm_num
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hRow g (List.mem_toFinset.mp hg)) (by norm_num)) hnon
    _ = (2*degreeGateIncDegree A e)*(2*H) := by rw [←Finset.sum_mul,degree_gate_adj_row_sum G A hA]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hRow e he) (show (0:ℝ)≤2 by norm_num))
        (show 0≤2*H by positivity)
      exact h.trans_eq (by ring)

theorem degree_gate_walk2_column_l2_sq (N K : ℕ) (G : Graph) (A : Finset Offer)
    (hA : ∀ t∈A,Eligible G t) (hG : ∀ e∈G,e.1<e.2 ∧ e.2<N)
    (hK : ∀ x y w : ℕ, x<N → y<N → w<N → x≠y → x≠w → y≠w →
      (degreeGateTripleLabelSet N G x y w).card≤K)
    (H : ℝ) (hH : 0≤H) (hRow : ∀ g∈G,degreeGateIncDegree A g≤H)
    (e : Edge) (he : e∈G) :
    (∑ f∈G.toFinset,(degreeGateWalk2 G.toFinset A e f)^2) ≤
      4*H^2*(1+(K+4:ℕ)) := by
  classical
  let R := G.toFinset
  let W := degreeGateWalk2 R A e
  let V : ℝ := (K+4:ℕ)
  have hE : e∈R := List.mem_toFinset.mpr he
  have hNonneg (f : Edge) : 0≤W f := degree_gate_walk2_nonnegative R A e f
  have hRowSum := degree_gate_walk2_row_sum G A hA e H hH hRow he
  have hDiag : W e≤2*H := by
    dsimp [W,R]
    rw [degree_gate_walk2_diagonal G A hA]
    linarith only [hRow e he]
  calc
    _ = W e^2 + ∑ f∈R.erase e,(W f)^2 :=
      (Finset.add_sum_erase R (fun f => (W f)^2) hE).symm
    _ ≤ (2*H)^2 + ∑ f∈R.erase e,V*W f := by
      apply add_le_add (pow_le_pow_left₀ (hNonneg e) hDiag 2)
      apply sum_le_sum
      intro f hf
      obtain ⟨hE',hF⟩ := mem_erase.mp hf
      have hOff := degree_gate_walk2_offdiag N K G A hA hG hK e f he (List.mem_toFinset.mp hF)
        (Ne.symm hE')
      exact (sq (W f)).symm ▸ (mul_le_mul_of_nonneg_right hOff (hNonneg f))
    _ ≤ (2*H)^2 + V*(4*H^2) := by
      rw [←Finset.mul_sum]
      apply add_le_add_right _ _
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun f _ _=>hNonneg f))
      exact hRowSum
    _ = _ := by dsimp [V]; ring

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
