module


public import TerminalDegreeLateEnergyPortableT4Asym
public import TerminalDegreeLateEnergyPortableT4Pass
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open JSP960.BookPrivateCavity JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival JSP960.BookSingleSurvival
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.RemovalTerminalLaw
open JSP960.TerminalDegreeAdaptive
open IntegerCut OffPathEnvelope SpreadFromGuard Filter Set
open scoped Topology
noncomputable section

set_option maxHeartbeats 3000000 in
theorem t4_uniform_portable_fixed_template_positive (k v : ℕ) (hk : 2≤k)
    (M j fuel : ℕ) (hM : 3≤M) (hj : 3≤2^(j+1))
    (hSize : 1≤(2*(1/(M:ℝ)))*((2^j-1:ℕ):ℝ))
    (hK : 8≤(((1/(96*(M:ℝ)))/4)/(2*((2^(j+1):ℕ):ℝ)))*(fuel:ℝ))
    (hRange : ((k:ℝ)+55)*(1/(M:ℝ))<1/2) (τ : ℝ) (hτ : 0<τ) :
    ∀ᶠ n : ℕ in atTop, ∀ (F : Finset Edge),F.card=k →
      (∀ e∈F,e∈physicalCompleteGraph n) →
      (∀ t : Offer,¬faceEdges t⊆F) →
      ∀ labels : Fin v→ℕ,
      (∀ e∈F,e.1∈Finset.univ.image labels ∧ e.2∈Finset.univ.image labels) →
      |t4OriginalPositive n F/(t4Nominal n)^k-1|<τ := by
  classical
  let η : ℝ := 1/(M:ℝ)
  let a : ℝ := 1/(96*(M:ℝ))
  have hM0 : (0:ℝ)<M := by exact_mod_cast (show 0<M by omega)
  have hη : 0<η := by dsimp [η]; positivity
  have hη1 : η≤1/2 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (show 2≤M by omega))
  have ha : 0<a := by dsimp [a]; positivity
  have haη : a≤2*η := by
    dsimp [a,η]
    rw [show (1:ℝ)/(96*(M:ℝ))=(1/(M:ℝ))/96 by field_simp; ring]
    linarith only [show 0<1/(M:ℝ) by positivity]
  let good := lateDegreePortableGuard η a j
  let q := (k:ℝ)+1
  have hq : 0≤q := by positivity
  have hqk : (k:ℝ)<q := by dsimp [q]; linarith
  have hS := t4_arbitrary_cut_spread_limit ha hη hη1 q hq k
  have hSmall := t4_portable_beta_log_limit ha hη hη1 k
  obtain ⟨hR,hRho,hRhop⟩ := t4_portable_errors_tend_zero ha hη hη1 q hq k v hqk hRange
  have hQuant := t4_portable_original_positive_quantitative ha hη hη1 haη j fuel hj hSize hK
    good (fun _ _ _ hg=>hg.1) (fun _ _ hg=>hg.2.2) q hq
    (t4_portable_reciprocal_good_pass M j hM q hq)
  let ε (n : ℕ) := 3*(n:ℝ)^(-a/4)
  let ρ (n : ℕ) := 5*(n:ℝ)^(-q)
  let A (n : ℕ) := (1-ε n)^k*
    (t4PortableP η n ^ t4PortableAlpha η a k n/(t4PortableP η n)^k - ρ n/(t4PortableP η n)^k) -
    lateDegreePortableError η a q k v n/(t4PortableBase η n)^k
  let B (n : ℕ) := (1+ε n)^k*lateDegreePortableSpread η a q k n +
    lateDegreePortableError η a q k v n/(t4PortableBase η n)^k+ρ n/(t4PortableBase η n)^k
  let c (n : ℕ) := Real.sqrt (1-(1+2*actualCodegreeTarget η n)⁻¹)^k
  have hε : Tendsto ε atTop (𝓝 0) := by
    have h := ((tendsto_rpow_neg_atTop (show 0<a/4 by positivity)).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul (3:ℝ)
    simpa only [ε,neg_div,mul_zero] using h
  have h1 : Tendsto (fun _ : ℕ=>(1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hE : Tendsto (fun n=>(1-ε n)^k) atTop (𝓝 1) := by
    simpa only [sub_zero,one_pow] using (h1.sub hε).pow k
  have hE' : Tendsto (fun n=>(1+ε n)^k) atTop (𝓝 1) := by
    simpa only [add_zero,one_pow] using (h1.add hε).pow k
  have hA : Tendsto A atTop (𝓝 1) := by
    simpa only [A,ρ,sub_zero,one_mul] using (hE.mul (hSmall.2.sub hRhop)).sub hR
  have hB : Tendsto B atTop (𝓝 1) := by
    simpa only [B,ρ,add_zero,one_mul,lateDegreePortableSpread] using ((hE'.mul hS.2).add hR).add hRho
  have hC : Tendsto c atTop (𝓝 1) := by simpa only [c,one_pow] using (t4_portable_benchmark_correction_limit hη hη1).pow k
  have hAC : Tendsto (fun n=>A n*c n) atTop (𝓝 1) := by simpa only [one_mul] using hA.mul hC
  have hBC : Tendsto (fun n=>B n*c n) atTop (𝓝 1) := by simpa only [one_mul] using hB.mul hC
  filter_upwards [hQuant,hS.1,hSmall.1,
    hAC.eventually (Ioi_mem_nhds (show 1-τ<1 by linarith)),
    hBC.eventually (Iio_mem_nhds (show 1<1+τ by linarith)),eventually_ge_atTop (12:ℕ)] with n hTrue hLoss hBsmall hAL hBU hn
  intro F hF hStart hFree labels hKnown
  let U := Finset.univ.image labels
  let p := t4PortableP η n
  let Q := benchmark (actualCodegreeTarget η n) 1
  let S := lateDegreePortableSpread η a q k n
  let R := lateDegreePortableError η a q k v n
  let b := t4PortableBase η n
  let Nom := t4Nominal n
  let P := t4OriginalPositive n F
  have hn0 : 0<n := by omega
  have hx : 0<(n:ℝ) := by exact_mod_cast hn0
  have hco := integer_cut_polynomial_corridor hη.le hη1 hn
  have hp : 0<p := (Real.rpow_pos_of_pos hx _).trans_le hco.1
  have hD : 0<actualCodegreeTarget η n := (Real.rpow_pos_of_pos hx _).trans_le hco.2.2.1
  have hQ : 0<Q := benchmark_pos hD.le (by norm_num)
  have hb : 0<b := mul_pos hp hQ
  have hn' : 0<Nom := inv_pos.mpr (Real.sqrt_pos.2 (mul_pos (by norm_num) hx))
  have hU0 : U.card≤v := (Finset.card_image_le).trans (by simp)
  have hUc : (U.card:ℝ)≤v := by exact_mod_cast hU0
  have hbd : t4PortableB η a k n<1 := hBsmall.trans_lt (by norm_num)
  have hGL : spreadLoss (F.card+6*t4Depth q n+1) ((n:ℝ)^(2*η)) ((n:ℝ)^(-a))≤1 := by
    rw [hF]
    exact hLoss
  have hTrue' := hTrue F (hF.symm ▸ hk) hStart hFree v labels hKnown hGL
    (show 3*((F.card:ℝ)*((1+(n:ℝ)^(-a))/(1-(n:ℝ)^(-a))))/t4PortableM η n<1 by rw [hF]; exact hbd)
  try dsimp only at hTrue'
  rw [hF] at hTrue'
  let Q0 := (k:ℝ)^2*((n:ℝ)^(-q)*S*p^k+S*p^(k+1)*
    ((U.card:ℝ)^2+16*((v:ℝ)+4)/((3:ℝ)/4)^2*(scale (actualCodegreeTarget η n))^27))
  have hRisk : Q0≤R := by
    have hv2 := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) U.card) hUc 2
    have hS0 : 0≤S := Real.exp_nonneg _
    change _≤ (k:ℝ)^2*((n:ℝ)^(-q)*S*p^k+S*p^(k+1)*
      ((v:ℝ)^2+16*((v:ℝ)+4)/((3:ℝ)/4)^2*(scale (actualCodegreeTarget η n))^27))
    dsimp only [Q0]
    gcongr
  change (1-ε n)^k*Q^k*(p^t4PortableAlpha η a k n-ρ n)-Q0≤P ∧
    P≤(1+ε n)^k*Q^k*(S*p^k)+Q0+ρ n at hTrue'
  have hPlo : (1-ε n)^k*Q^k*(p^t4PortableAlpha η a k n-ρ n)-R≤P := by linarith only [hTrue'.1,hRisk]
  have hPhi : P≤(1+ε n)^k*Q^k*(S*p^k)+R+ρ n := by linarith only [hTrue'.2,hRisk]
  have hAN : A n≤P/b^k := by
    apply (le_div_iff₀ (pow_pos hb _)).mpr
    convert hPlo using 1
    change ((1-ε n)^k*(p^t4PortableAlpha η a k n/p^k-ρ n/p^k)-R/(p*Q)^k)*(p*Q)^k=_
    rw [mul_pow]
    field_simp [hp.ne',hQ.ne']
    ring
  have hBN : P/b^k≤B n := by
    apply (div_le_iff₀ (pow_pos hb _)).mpr
    convert hPhi using 1
    change ((1+ε n)^k*S+R/(p*Q)^k+ρ n/(p*Q)^k)*(p*Q)^k =
      (1+ε n)^k*Q^k*(S*p^k)+R+ρ n
    rw [mul_pow]
    field_simp [hp.ne',hQ.ne']
    ring
  have hcEq := t4_benchmark_cut_correction hn0 hp (rfl : actualCodegreeTarget η n=(n:ℝ)*p^2)
  have hnEq : P/Nom^k=(P/b^k)*c n := by
    have hbEq : b^k=Nom^k*c n := by
      change (p*Q)^k=_
      rw [hcEq,mul_pow]
    have hQ0 : b^k≠0 := (pow_pos hb _).ne'
    have hN0 : Nom^k≠0 := (pow_pos hn' _).ne'
    apply (div_eq_iff hN0).mpr
    rw [mul_assoc,mul_comm (c n),←hbEq]
    exact (div_mul_cancel₀ _ hQ0).symm
  have hC0 : 0≤c n := by unfold c; positivity
  have hL : A n*c n≤P/Nom^k := hnEq.symm ▸ mul_le_mul_of_nonneg_right hAN hC0
  have hU : P/Nom^k≤B n*c n := hnEq.symm ▸ mul_le_mul_of_nonneg_right hBN hC0
  change 1-τ<A n*c n at hAL
  change B n*c n<1+τ at hBU
  change |P/Nom^k-1|<τ
  apply abs_lt.mpr
  constructor
  · apply (lt_sub_iff_add_lt).mpr
    rw [neg_add_eq_sub]
    exact hAL.trans_le hL
  · apply (sub_lt_iff_lt_add).mpr
    rw [add_comm]
    exact hU.trans_lt hBU

theorem t4_uniform_any_fixed_template_positive (k v : ℕ) (hk : 2≤k) (τ : ℝ) (hτ : 0<τ) :
    ∀ᶠ n : ℕ in atTop, ∀ (F : Finset Edge),F.card=k →
      (∀ e∈F,e∈physicalCompleteGraph n) →
      (∀ t : Offer,¬faceEdges t⊆F) →
      ∀ labels : Fin v→ℕ,
      (∀ e∈F,e.1∈Finset.univ.image labels ∧ e.2∈Finset.univ.image labels) →
      |t4OriginalPositive n F/(t4Nominal n)^k-1|<τ := by
  let M := 2*(k+56)
  let η : ℝ := 1/(M:ℝ)
  let a : ℝ := 1/(96*(M:ℝ))
  let j := M
  have hM : 3≤M := by dsimp [M]; omega
  have hM0 : (0:ℝ)<M := by exact_mod_cast (show 0<M by omega)
  have hRange : ((k:ℝ)+55)*η<1/2 := by
    dsimp [η]
    rw [mul_one_div]
    apply (div_lt_iff₀ hM0).mpr
    dsimp [M]
    push_cast
    linarith
  have hPow (l : ℕ) : l+1≤2^l := by
    induction l with
    | zero => decide
    | succ l ih => rw [pow_succ]; omega
  have hj : 3≤2^(j+1) := by have H := hPow (j+1); change M+1+1≤2^(j+1) at H; omega
  have hSize : 1≤(2*η)*((2^j-1:ℕ):ℝ) := by
    have H := hPow j
    have H' : (M:ℝ)≤((2^j-1:ℕ):ℝ) := by exact_mod_cast (show M≤2^j-1 by dsimp [j] at *; omega)
    refine (show (1:ℝ)≤(2*η)*(M:ℝ) by dsimp [η]; field_simp).trans
      (mul_le_mul_of_nonneg_left H' (by positivity))
  obtain ⟨fuel,hFuel⟩ := exists_nat_ge (8/((a/4)/(2*((2^(j+1):ℕ):ℝ))))
  have hDen : 0<(a/4)/(2*((2^(j+1):ℕ):ℝ)) := by positivity
  have hK : 8≤((a/4)/(2*((2^(j+1):ℕ):ℝ)))*(fuel:ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ hDen).mp hFuel
  let good := lateDegreePortableGuard η a j
  exact t4_uniform_portable_fixed_template_positive k v hk M j fuel hM hj hSize hK hRange τ hτ

#print axioms t4_uniform_any_fixed_template_positive
end
end JSP960.BookPrivateCavity.SameM

