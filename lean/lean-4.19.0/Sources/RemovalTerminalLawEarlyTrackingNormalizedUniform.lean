module

public import RemovalTerminalLawEarlyTrackingNormalizedTail
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess
open scoped BigOperators

set_option maxHeartbeats 900000 in
/-- Quantitative all-pair and all-time bound around each pair's actual
initial count. The external signed-drift guard remains a hypothesis. -/
theorem allPair_normalized_uniform (T : Finset Offer) (F E : Finset Edge)
    (stop : TrackingState → Prop) (m₀ L a : ℝ) (B : ℕ → ℝ) (n : ℕ)
    (s : TrackingState) (hm₀ : 0 < m₀) (hm : 3 ≤ m₀-3*(n:ℝ))
    (hL : 0 < L) (ha : 0 ≤ a) (hasmall : 3*a ≤ 8*L) (h0 : s.index=0)
    (hB : ∀ i, 0 ≤ B i) (hbudget : (∑ i ∈ Finset.range n, B i) ≤ a/2)
    (hgood : ∀ e ∈ E, ∀ z, ¬stop z → z.index < n →
      (ordinaryChoices T z.graph F).Nonempty → z.graph.Nodup ∧
      (z.graph.toFinset.card:ℝ)=m₀-3*(z.index:ℝ) ∧
      trackedDrift T z.graph F e ≤
        L*((z.graph.toFinset.card:ℝ)/m₀)^2/(z.graph.toFinset.card:ℝ) ∧
      |((6/(z.graph.toFinset.card:ℝ)-9/(z.graph.toFinset.card:ℝ)^2)*
          ((allPairWedges T z.graph e).card:ℝ)-trackedDrift T z.graph F e)/
          (((z.graph.toFinset.card:ℝ)-3)/m₀)^2| ≤ B z.index) :
    let p (i : ℕ) := (m₀-3*(i:ℝ))/m₀;
    trackingHit T F (fun z => stop z ∨ n ≤ z.index)
      (fun z => ∃ e ∈ E, z.index ≤ n ∧ a ≤
        |((allPairWedges T z.graph e).card:ℝ)/(p z.index)^2-
          ((allPairWedges T s.graph e).card:ℝ)|) n s ≤
      2*(E.card:ℝ)*Real.exp (-a^2*(p n)^2/(64*L)) := by
  let p (i : ℕ) := (m₀-3*(i:ℝ))/m₀
  let θ := a*(p n)^2/(16*L)
  let S (z : TrackingState) := stop z ∨ n ≤ z.index
  let C (e : Edge) (z : TrackingState) := ((allPairWedges T z.graph e).card:ℝ)
  let P (e : Edge) (z : TrackingState) :=
    z.index ≤ n ∧ a ≤ |C e z/(p z.index)^2-C e s|
  have hθ : 0 ≤ θ := by dsimp [θ]; positivity
  have hp : 0 < p n := div_pos (by linarith) hm₀
  have hp0 : p s.index=1 := by simp [p,h0,hm₀.ne']
  have hsmall : 3*θ ≤ (p n)^2 := by
    have h := mul_le_mul_of_nonneg_right hasmall (sq_nonneg (p n))
    dsimp [θ]
    rw [←mul_div_assoc]
    apply (div_le_iff₀ (show 0 < 16*L by positivity)).mpr
    nlinarith [mul_nonneg hL.le (sq_nonneg (p n))]
  have he : -θ*a + θ*(∑ i ∈ Finset.range n, B i)+4*L*θ^2/(p n)^2 ≤
      -a^2*(p n)^2/(64*L) := by
    have hb := mul_le_mul_of_nonneg_left hbudget hθ
    have heq : -θ*a+θ*(a/2)+4*L*θ^2/(p n)^2 = -a^2*(p n)^2/(64*L) := by
      have heaux (P : ℝ) (hP : P≠0) :
          -(a*P^2/(16*L))*a+(a*P^2/(16*L))*(a/2)+
            4*L*(a*P^2/(16*L))^2/P^2 = -a^2*P^2/(64*L) := by
        field_simp [hL.ne',hP]
        ring
      exact heaux (p n) hp.ne'
    linarith only [hb,heq]
  have hOne (e : Edge) (hmem : e ∈ E) :
      trackingHit T F S (P e) n s ≤ 2*Real.exp (-a^2*(p n)^2/(64*L)) := by
    let Pp (z : TrackingState) := z.index ≤ n ∧ C e s+a ≤ C e z/(p z.index)^2
    let Pm (z : TrackingState) := z.index ≤ n ∧ -C e s+a ≤ -C e z/(p z.index)^2
    have hMor : ∀ z, P e z → Pp z ∨ Pm z := by
      intro z hz
      obtain ⟨hi,hh⟩ := hz
      by_cases h : 0 ≤ C e z/(p z.index)^2-C e s
      · rw [abs_of_nonneg h] at hh
        exact Or.inl ⟨hi,by linarith⟩
      · rw [abs_of_neg (lt_of_not_ge h)] at hh
        exact Or.inr ⟨hi,by rw [neg_div]; linarith⟩
    have hb₁ := allPair_normalized_stopped_tail T F e stop m₀ L θ
      (C e s+a) B 1 n s hm₀ hm hB hL.le hθ (by norm_num) h0 hsmall (hgood e hmem)
    have hb₂ := allPair_normalized_stopped_tail T F e stop m₀ L θ
      (-C e s+a) B (-1) n s hm₀ hm hB hL.le hθ (by norm_num) h0 hsmall (hgood e hmem)
    dsimp only at hb₁ hb₂
    change trackingHit T F (fun z => stop z ∨ n ≤ z.index)
      (fun z => z.index ≤ n ∧ C e s+a ≤ 1*C e z/(p z.index)^2) n s ≤
      Real.exp (-θ*(C e s+a-1*C e s/(p s.index)^2)+ θ*(∑ i ∈ Finset.range n, B i)+4*L*θ^2/(p n)^2) at hb₁
    change trackingHit T F (fun z => stop z ∨ n ≤ z.index)
      (fun z => z.index ≤ n ∧ -C e s+a ≤ (-1)*C e z/(p z.index)^2) n s ≤
      Real.exp (-θ*(-C e s+a-(-1)*C e s/(p s.index)^2)+ θ*(∑ i ∈ Finset.range n, B i)+4*L*θ^2/(p n)^2) at hb₂
    simp only [one_mul,hp0,one_pow,div_one,add_sub_cancel_left,neg_one_mul] at hb₁ hb₂
    have hb₁' : trackingHit T F S Pp n s ≤ Real.exp (-a^2*(p n)^2/(64*L)) :=
      hb₁.trans (Real.exp_le_exp.mpr he)
    have hb₂' : trackingHit T F S Pm n s ≤ Real.exp (-a^2*(p n)^2/(64*L)) :=
      hb₂.trans (Real.exp_le_exp.mpr he)
    have hh := (trackingHit_mono T F S (P e) _ hMor n s).trans
      (trackingHit_or T F S Pp Pm n s)
    linarith [(add_le_add hb₁' hb₂')]
  have H := trackingHit_union E T F S P n s
  refine H.trans ((Finset.sum_le_sum hOne).trans_eq ?_)
  change (∑ _i ∈ E, 2*Real.exp (-a^2*(p n)^2/(64*L))) = 2*(E.card:ℝ)*Real.exp (-a^2*(p n)^2/(64*L))
  rw [Finset.sum_const,nsmul_eq_mul]
  ring

end JSP960.RemovalTerminalLaw
