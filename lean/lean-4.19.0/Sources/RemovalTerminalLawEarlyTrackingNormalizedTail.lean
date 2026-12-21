module

public import RemovalTerminalLawEarlyTrackingNormalized
public import RemovalTerminalLawEarlyTrackingInduced
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess
open scoped BigOperators

theorem trackedDrift_nonneg (T : Finset Offer) (g : Graph) (F : Finset Edge) (e : Edge) :
    0 ≤ trackedDrift T g F e := by
  unfold trackedDrift
  exact div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)

set_option maxHeartbeats 1400000 in
/-- Scale-sensitive real accepted-chain pair control. A signed drift
envelope `B` and the size bound for true conditional losses are separate
hypotheses. For either orientation, conditional noise is paid only at
the final inverse-square density, rather than by a global crude variance. -/
theorem allPair_normalized_stopped_tail (T : Finset Offer) (F : Finset Edge) (e : Edge)
    (stop : TrackingState → Prop) (m₀ L θ a : ℝ) (B : ℕ → ℝ) (σ : ℝ)
    (n : ℕ) (s : TrackingState) (hm₀ : 0 < m₀) (hm : 3 ≤ m₀-3*(n:ℝ))
    (hB : ∀ i, 0 ≤ B i) (hL : 0 ≤ L) (hθ : 0 ≤ θ) (hσ : |σ|=1) (h0 : s.index=0)
    (hsmall : 3*θ ≤ ((m₀-3*(n:ℝ))/m₀)^2)
    (hgood : ∀ z, ¬stop z → z.index < n →
      (ordinaryChoices T z.graph F).Nonempty → z.graph.Nodup ∧
      (z.graph.toFinset.card:ℝ)=m₀-3*(z.index:ℝ) ∧
      trackedDrift T z.graph F e ≤
        L*((z.graph.toFinset.card:ℝ)/m₀)^2/(z.graph.toFinset.card:ℝ) ∧
      |((6/(z.graph.toFinset.card:ℝ)-9/(z.graph.toFinset.card:ℝ)^2)*
          ((allPairWedges T z.graph e).card:ℝ)-trackedDrift T z.graph F e)/
          (((z.graph.toFinset.card:ℝ)-3)/m₀)^2| ≤ B z.index) :
    let p (i : ℕ) := (m₀-3*(i:ℝ))/m₀;
    let score (z : TrackingState) := σ*((allPairWedges T z.graph e).card:ℝ)/(p z.index)^2;
    trackingHit T F (fun z => stop z ∨ n ≤ z.index)
      (fun z => z.index ≤ n ∧ a ≤ score z) n s ≤
      Real.exp (-θ*(a-score s)+ θ*(∑ i ∈ Finset.range n, B i) + 4*L*θ^2/(p n)^2) := by
  let m (i : ℕ) := m₀-3*(i:ℝ)
  let p (i : ℕ) := m i/m₀
  let score (z : TrackingState) := σ*((allPairWedges T z.graph e).card:ℝ)/(p z.index)^2
  let q (i : ℕ) := if i<n then θ*B i + 12*L*θ^2*m₀^2/(m i*(m (i+1))^2) else 0
  have hmpos (i : ℕ) (hi : i≤n) : 0 < m i := by
    have hi' : (i:ℝ) ≤ (n:ℝ) := by exact_mod_cast hi
    dsimp [m]; linarith
  have hp (i : ℕ) (hi : i≤n) : 0 < p i := div_pos (hmpos i hi) hm₀
  have hq : ∀ i, 0 ≤ q i := by
    intro i
    by_cases hi : i<n
    · have hm1 := hmpos (i+1) hi
      have hm0 := hmpos i hi.le
      have hb0 := hB i
      simp only [q,hi,ite_true]
      positivity
    · simp [q,hi]
  have H := trackingHit_score_budget T F stop score q hq θ a hθ n s h0 ?_
  · apply H.trans
    apply Real.exp_le_exp.mpr
    have hsum : (∑ i ∈ Finset.range n, q i) = θ*(∑ i ∈ Finset.range n, B i) +
        (4*L*θ^2*m₀^2)*(∑ i ∈ Finset.range n, 3/(m i*(m (i+1))^2)) := by
      rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      simp only [q,Finset.mem_range.mp hi,ite_true]
      ring
    rw [hsum]
    have hh := allPair_inverse_square_budget m₀ n (by linarith)
    change _ ≤ 1/(m n)^2-1/m₀^2 at hh
    have htail : (4*L*θ^2*m₀^2)*(1/(m n)^2-1/m₀^2) ≤ 4*L*θ^2/(p n)^2 := by
      have he : 4*L*θ^2/(p n)^2 = (4*L*θ^2*m₀^2)*(1/(m n)^2) := by
        rw [show p n=m n/m₀ by rfl,div_pow,div_div_eq_mul_div]
        ring
      rw [he]
      exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)
    have hfinal := (mul_le_mul_of_nonneg_left hh (show 0 ≤ 4*L*θ^2*m₀^2 by positivity)).trans htail
    linarith only [hfinal]
  intro z hz hi _ hA
  obtain ⟨hnd,hme,hdr,hbias⟩ := hgood z hz hi hA
  let C := ((allPairWedges T z.graph e).card:ℝ)
  let d := trackedDrift T z.graph F e
  let p' := p (z.index+1)
  let q' := ((6/m z.index-9/(m z.index)^2)*C-d)/(p')^2
  have hp' := hp (z.index+1) hi
  have hmj := hmpos z.index hi.le
  have hmj' := hmpos (z.index+1) hi
  have hmrel : m z.index = m (z.index+1)+3 := by dsimp [m];push_cast;ring
  have hmin : 3 ≤ m (z.index+1) := by
    have hs : ((z.index+1:ℕ):ℝ) ≤ (n:ℝ) := by exact_mod_cast hi
    dsimp [m]; linarith
  have h3 : 3 < (z.graph.toFinset.card:ℝ) := by
    rw [hme]
    change 3 < m z.index
    linarith
  have hprev : p z.index ≤ 2*p' := by
    have hh : m z.index ≤ 2*m (z.index+1) := by linarith
    have hdiv := div_le_div_of_nonneg_right hh hm₀.le
    change (m z.index)/m₀ ≤ 2*(m (z.index+1)/m₀)
    rw [mul_div_assoc] at hdiv
    exact hdiv
  have hposq : 0 ≤ p z.index := (hp z.index hi.le).le
  have hpp : ((z.graph.toFinset.card:ℝ)-3)/m₀=p' := by
    rw [hme]
    change (m z.index-3)/m₀ = m (z.index+1)/m₀
    rw [hmrel]
    ring
  change (z.graph.toFinset.card:ℝ)=m z.index at hme
  rw [hpp,hme] at hbias
  change |q'| ≤ B z.index at hbias
  rw [hme] at hdr
  change d ≤ L*(p z.index)^2/m z.index at hdr
  have hscale : |-σ*θ/p'^2| ≤ 1/3 := by
    have hf : p n ≤ p' := by
      have hh : ((z.index+1:ℕ):ℝ) ≤ (n:ℝ) := by exact_mod_cast hi
      apply div_le_div_of_nonneg_right _ hm₀.le
      dsimp [m]; linarith
    have hsq : (p n)^2 ≤ p'^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hf) (add_nonneg (hp n le_rfl).le hp'.le)]
    rw [abs_div,abs_mul,abs_neg,hσ,abs_of_nonneg hθ,one_mul,abs_of_pos (sq_pos_of_pos hp')]
    apply (div_le_iff₀ (sq_pos_of_pos hp')).mpr
    linarith
  have hσbias : σ*q' ≤ B z.index := by
    have ha := le_abs_self (σ*q')
    rw [abs_mul,hσ,one_mul] at ha
    exact ha.trans hbias
  have hstep (u : Offer) :
      θ*(score (trackingNext T F z u)-score z) =
        θ*σ*q' + (-σ*θ/p'^2)*(trackedLoss T z.graph e u-d) := by
    have hh := allPair_normalized_step T z.graph e u m₀ hnd h3
    dsimp only at hh
    rw [hpp,hme] at hh
    change ((allPairWedges T (removeOffer z.graph u) e).card:ℝ)/p'^2-C/(p z.index)^2 =
        ((6/m z.index-9/(m z.index)^2)*C-trackedLoss T z.graph e u)/p'^2 at hh
    change θ*(σ*((allPairWedges T (removeOffer z.graph u) e).card:ℝ)/p'^2-σ*C/(p z.index)^2) = _
    rw [mul_div_assoc,mul_div_assoc,←mul_sub,hh]
    dsimp [q']
    ring
  let A := ordinaryChoices T z.graph F
  let v := -σ*θ/p'^2
  have hmgf : (∑ u ∈ A, Real.exp (v*(trackedLoss T z.graph e u-d)))/(A.card:ℝ) ≤
    Real.exp (trackedPsi v*d) := by
    simpa only [trackedLoss,trackedDrift,trackedPsi,mul_comm v 3,d,A] using
      allPair_conditional_mgf T z.graph F e hA v
  have hfact : (∑ u ∈ A, Real.exp (θ*(score (trackingNext T F z u)-score z)))/(A.card:ℝ) =
      Real.exp (θ*σ*q')*((∑ u ∈ A, Real.exp (v*(trackedLoss T z.graph e u-d)))/(A.card:ℝ)) := by
    rw [← mul_div_assoc,Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun u _ => by rw [hstep u,Real.exp_add]
  change (∑ u ∈ A, Real.exp (θ*(score (trackingNext T F z u)-score z)))/(A.card:ℝ) ≤ _
  rw [hfact]
  apply (mul_le_mul_of_nonneg_left hmgf (Real.exp_nonneg _)).trans
  rw [←Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hvarsq : (p z.index)^2 ≤ 4*p'^2 := by
    have hv := mul_nonneg (sub_nonneg.mpr hprev) (add_nonneg (by positivity : 0 ≤ 2*p') hposq)
    nlinarith only [hv]
  have hsig : σ^2=1 := by rw [←sq_abs,hσ]; norm_num
  have hd0 := trackedDrift_nonneg T z.graph F e
  have hbound := (mul_le_mul_of_nonneg_right (trackedPsi_le_square v hscale) hd0).trans
    (mul_le_mul_of_nonneg_left hdr (show 0 ≤ 3*v^2 by positivity))
  have heq : 3*v^2*(L*(p z.index)^2/m z.index) =
      (3*θ^2*L/(m z.index*(p')^4))*(p z.index)^2 := by
    have heaux (M P S : ℝ) (hM : M ≠ 0) (hP : P ≠ 0) :
        3*(-σ*θ/P^2)^2*(L*S^2/M) = (3*θ^2*L/(M*P^4))*S^2 := by
      have hvp : (-σ*θ/P^2)^2 = θ^2/P^4 := by
        rw [div_pow,mul_pow,neg_sq,hsig,one_mul,←pow_mul]
      rw [hvp]
      field_simp [hM,hP]

    exact heaux (m z.index) p' (p z.index) hmj.ne' hp'.ne'
  rw [heq] at hbound
  have hh := hbound.trans (mul_le_mul_of_nonneg_left hvarsq
      (show 0 ≤ 3*θ^2*L/(m z.index*p'^4) by positivity))
  have he : 3*θ^2*L/(m z.index*p'^4)*(4*p'^2) =
      12*L*θ^2*m₀^2/(m z.index*(m (z.index+1))^2) := by
    have he' : p' = m (z.index+1)/m₀ := rfl
    rw [he']
    field_simp [hm₀.ne',hmj.ne',hmj'.ne']
    ring
  rw [he] at hh
  simp only [q,hi,ite_true]
  have hbia := mul_le_mul_of_nonneg_left hσbias hθ
  rw [←mul_assoc] at hbia
  exact add_le_add hbia hh

end JSP960.RemovalTerminalLaw
