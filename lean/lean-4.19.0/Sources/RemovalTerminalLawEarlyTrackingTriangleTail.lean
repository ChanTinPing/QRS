module

public import RemovalTerminalLawEarlyTrackingTriangleNoise
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess
open scoped BigOperators

private theorem triangleOrdinaryEmpty_eq_live (T : Finset Offer) (g : Graph) :
    ordinaryChoices T g ∅ = liveProposals T g := by
  classical
  ext t
  simp [ordinaryChoices,liveProposals,touches]

/-- Drift numerator for the density-normalized actual triangle count. -/
noncomputable def actualTriangleDriftNumerator (T : Finset Offer) (g : Graph) : ℝ :=
  let m := (g.toFinset.card:ℝ)
  let Q := ((liveProposals T g).card:ℝ)
  2-actualTriangleCodegreeVariation T g/Q-(27/m^2-27/m^3)*Q

theorem actualTriangle_normalized_increment (T : Finset Offer) (g : Graph)
    (hnd : g.Nodup) (hne : (liveProposals T g).Nonempty)
    (m₀ : ℝ) (hm : 3 < (g.toFinset.card:ℝ)) (u : Offer) :
    let A := liveProposals T g;
    let Q := (A.card:ℝ);
    let m := (g.toFinset.card:ℝ);
    let p := m/m₀;
    let p' := (m-3)/m₀;
    let X (t : Offer) := Q-((liveProposals T (removeOffer g t)).card:ℝ);
    let d := (∑ t ∈ A, X t)/Q;
    ((liveProposals T (removeOffer g u)).card:ℝ)/p'^3-Q/p^3 =
      (actualTriangleDriftNumerator T g-(X u-d))/p'^3 := by
  let A := liveProposals T g
  let Q := (A.card:ℝ)
  let m := (g.toFinset.card:ℝ)
  let X (t : Offer) := Q-((liveProposals T (removeOffer g t)).card:ℝ)
  let d := (∑ t ∈ A, X t)/Q
  have hmp : 0 < m := by linarith
  have hm' : 0 < m-3 := by linarith
  have hm0 : g.toFinset.Nonempty := Finset.card_pos.mp
    (by exact_mod_cast (show (0:ℝ) < (g.toFinset.card:ℝ) from hmp))
  have H := actual_triangle_loss_decompose T g hnd hm0 hne
  change d=9*Q/m-2+actualTriangleCodegreeVariation T g/Q at H
  change ((liveProposals T (removeOffer g u)).card:ℝ)/((m-3)/m₀)^3-Q/(m/m₀)^3 =
    (actualTriangleDriftNumerator T g-(X u-d))/((m-3)/m₀)^3
  rw [H]
  change _=(2-actualTriangleCodegreeVariation T g/Q-(27/m^2-27/m^3)*Q -
    (X u-(9*Q/m-2+actualTriangleCodegreeVariation T g/Q)))/((m-3)/m₀)^3
  dsimp [X]
  field_simp [hm'.ne',hmp.ne']
  ring

set_option maxHeartbeats 1100000 in
/-- Full accepted-window triangle concentration around its actual initial
value after normalization, for either sign. B pays only the genuine signed
drift (which is quadratic in the codegree error through the variation). -/
theorem actualTriangle_normalized_hit (T : Finset Offer)
    (stop : TrackingState → Prop) (m₀ K θ a σ : ℝ) (B : ℕ → ℝ)
    (n : ℕ) (s : TrackingState) (hm₀ : 0 < m₀) (hm : 3 ≤ m₀-3*(n:ℝ))
    (hB : ∀ i, 0 ≤ B i) (hK : 0 < K) (hθ : 0 ≤ θ) (hσ : |σ|=1) (h0 : s.index=0)
    (hsmall : 12*θ*K ≤ (m₀-3*(n:ℝ))/m₀)
    (hgood : ∀ z, ¬stop z → z.index < n →
      (liveProposals T z.graph).Nonempty → z.graph.Nodup ∧
      (z.graph.toFinset.card:ℝ)=m₀-3*(z.index:ℝ) ∧
      (∀ e ∈ z.graph, ((trackingWedges T z.graph e).card:ℝ) ≤
        K*((z.graph.toFinset.card:ℝ)/m₀)^2) ∧
      |actualTriangleDriftNumerator T z.graph/(((z.graph.toFinset.card:ℝ)-3)/m₀)^3| ≤
        B z.index) :
    let p (i : ℕ) := (m₀-3*(i:ℝ))/m₀;
    let score (z : TrackingState) := σ*((liveProposals T z.graph).card:ℝ)/(p z.index)^3;
    trackingHit T ∅ (fun z => stop z ∨ n ≤ z.index)
      (fun z => z.index ≤ n ∧ a ≤ score z) n s ≤
      Real.exp (-θ*(a-score s)+ θ*(∑ i ∈ Finset.range n, B i) + 96*θ^2*K^2*m₀/p n) := by
  let m (i : ℕ) := m₀-3*(i:ℝ)
  let p (i : ℕ) := m i/m₀
  let score (z : TrackingState) := σ*((liveProposals T z.graph).card:ℝ)/(p z.index)^3
  let q (i : ℕ) := if i<n then θ*B i+9*(θ*K*(p i)^2/(p (i+1))^3)^2 else 0
  have hmpos (i : ℕ) (hi : i≤n) : 0 < m i := by
    have hi' : (i:ℝ) ≤ (n:ℝ) := by exact_mod_cast hi
    dsimp [m]; linarith
  have hp (i : ℕ) (hi : i≤n) : 0 < p i := div_pos (hmpos i hi) hm₀
  have hq : ∀ i, 0 ≤ q i := by
    intro i
    by_cases hi : i<n
    · have hb := hB i
      simp only [q,hi,ite_true]
      positivity
    · simp [q,hi]
  have H := trackingHit_score_budget T ∅ stop score q hq θ a hθ n s h0 ?_
  · apply H.trans
    apply Real.exp_le_exp.mpr
    have hs : (∑ i ∈ Finset.range n, q i) = θ*(∑ i ∈ Finset.range n, B i)+
        ∑ i ∈ Finset.range n, 9*(θ*K*(p i)^2/(p (i+1))^3)^2 := by
      rw [Finset.mul_sum,←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      simp [q,Finset.mem_range.mp hi]
    rw [hs]
    have hbudget := actual_triangle_noise_budget m₀ K θ n hm₀ hm
    change _ ≤ 96*θ^2*K^2*m₀/p n at hbudget
    linarith only [hbudget]
  intro z hz hi _ hA
  rw [triangleOrdinaryEmpty_eq_live] at hA ⊢
  obtain ⟨hnd,hme,hcodeg,hbias⟩ := hgood z hz hi hA
  let A := liveProposals T z.graph
  let X (u : Offer) := ((A.card:ℝ)-((liveProposals T (removeOffer z.graph u)).card:ℝ))
  let d := (∑ u ∈ A, X u)/(A.card:ℝ)
  let p' := p (z.index+1)
  let b := actualTriangleDriftNumerator T z.graph/(p')^3
  let U := K*(p z.index)^2
  have hp' : 0 < p' := hp (z.index+1) hi
  have hU : 0 < U := mul_pos hK (sq_pos_of_pos (hp z.index hi.le))
  have hmrel : m z.index = m (z.index+1)+3 := by dsimp [m];push_cast;ring
  have hmin : 3 ≤ m (z.index+1) := by
    have hs : ((z.index+1:ℕ):ℝ) ≤ (n:ℝ) := by exact_mod_cast hi
    dsimp [m]; linarith
  have h3 : 3 < (z.graph.toFinset.card:ℝ) := by rw [hme]; change 3 < m z.index; linarith
  have hprev : p z.index ≤ 2*p' := by
    have hh : m z.index ≤ 2*m (z.index+1) := by linarith
    exact (div_le_div_of_nonneg_right hh hm₀.le).trans_eq (by ring)
  have hposq : 0 ≤ p z.index := (hp z.index hi.le).le
  have hpp : ((z.graph.toFinset.card:ℝ)-3)/m₀=p' := by
    rw [hme]
    change (m z.index-3)/m₀ = m (z.index+1)/m₀
    rw [hmrel]
    ring
  change (z.graph.toFinset.card:ℝ)=m z.index at hme
  rw [hpp] at hbias
  change |b| ≤ B z.index at hbias
  simp only [hme] at hcodeg
  change ∀ e ∈ z.graph, ((trackingWedges T z.graph e).card:ℝ) ≤ U at hcodeg
  have hvarsq : (p z.index)^2 ≤ 4*p'^2 := by
    have hv := mul_nonneg (sub_nonneg.mpr hprev) (add_nonneg (by positivity : 0 ≤ 2*p') hposq)
    nlinarith only [hv]
  have hσbias : σ*b ≤ B z.index := by
    have ha := le_abs_self (σ*b)
    rw [abs_mul,hσ,one_mul] at ha
    exact ha.trans hbias
  have hscale : |(-θ*σ)*U/p'^3| ≤ 1/3 := by
    have hf : p n ≤ p' := by
      have hh : ((z.index+1:ℕ):ℝ) ≤ (n:ℝ) := by exact_mod_cast hi
      apply div_le_div_of_nonneg_right _ hm₀.le
      dsimp [m]; linarith
    rw [abs_div,abs_mul,abs_mul,abs_neg,abs_of_nonneg hθ,hσ,mul_one,
      abs_of_pos hU,abs_of_pos (pow_pos hp' _)]
    apply (div_le_iff₀ (pow_pos hp' _) ).mpr
    have h1 := mul_le_mul_of_nonneg_left hvarsq (show 0 ≤ θ*K by positivity)
    have h2 := mul_le_mul_of_nonneg_right (hsmall.trans hf) (sq_nonneg p')
    dsimp [U]
    nlinarith only [h1,h2]
  have hstep (u : Offer) : θ*(score (trackingNext T ∅ z u)-score z) =
      θ*σ*b + (-θ*σ)*(X u-d)/p'^3 := by
    have hh := actualTriangle_normalized_increment T z.graph hnd hA m₀ h3 u
    dsimp only at hh
    rw [hpp,hme] at hh
    change ((liveProposals T (removeOffer z.graph u)).card:ℝ)/p'^3-
       (A.card:ℝ)/(p z.index)^3 = (actualTriangleDriftNumerator T z.graph-(X u-d))/p'^3 at hh
    change θ*(σ*((liveProposals T (removeOffer z.graph u)).card:ℝ)/p'^3-
       σ*(A.card:ℝ)/(p z.index)^3)=_
    rw [mul_div_assoc,mul_div_assoc,←mul_sub,hh]
    dsimp [b]
    ring
  have hmgf := actual_triangle_centered_mgf T z.graph hnd hA U p' (-θ*σ) hU hp' hcodeg hscale
  have heq : ((-θ*σ)*U/p'^3)^2 = (θ*K*(p z.index)^2/p'^3)^2 := by
    have hh : σ^2=1 := by rw [←sq_abs,hσ]; norm_num
    dsimp [U]
    simp [div_pow,mul_pow,hh]
    ring
  change (∑ u ∈ A, Real.exp ((-θ*σ)*(X u-d)/p'^3))/(A.card:ℝ) ≤
    Real.exp (9*((-θ*σ)*U/p'^3)^2) at hmgf
  rw [heq] at hmgf
  have hFact : (∑ u ∈ A, Real.exp (θ*(score (trackingNext T ∅ z u)-score z)))/(A.card:ℝ) =
      Real.exp (θ*σ*b)*((∑ u ∈ A, Real.exp ((-θ*σ)*(X u-d)/p'^3))/(A.card:ℝ)) := by
    rw [←mul_div_assoc,Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun u _ => by rw [hstep u,Real.exp_add]
  change (∑ u ∈ A, Real.exp (θ*(score (trackingNext T ∅ z u)-score z)))/(A.card:ℝ) ≤ _
  rw [hFact]
  apply (mul_le_mul_of_nonneg_left hmgf (Real.exp_nonneg _)).trans
  rw [←Real.exp_add]
  apply Real.exp_le_exp.mpr
  simp only [q,hi,ite_true]
  have hh := mul_le_mul_of_nonneg_left hσbias hθ
  rw [←mul_assoc] at hh
  exact add_le_add_left hh _

end JSP960.RemovalTerminalLaw
