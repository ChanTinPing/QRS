module


public import BookPrivateCavitySameMStaticObservedColorMarkov
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem physicalC4BridgeScale_matches_density {k : ℕ} (G : StaticParityGraphType V k)
    (n : ℝ) (hn : 0<n) (hCard : n=(Fintype.card V:ℝ)) :
    2*physicalC4BridgeScale G.1/(n^2*Real.sqrt n)=
      ((1+2/n)*(1+1/n)*(1-1/n)^2)*(scaledObservedDensity G)^5 := by
  let s := Real.sqrt n
  let p := observedDensity G.1
  have hs : 0<s := Real.sqrt_pos.mpr hn
  have hs2 : s^2=n := Real.sq_sqrt hn.le
  unfold physicalC4BridgeScale centeredC4Capacity scaledObservedDensity
  simp only [Fintype.card_sum,Fintype.card_bool,Nat.cast_add,Nat.cast_ofNat]
  rw [←hCard]
  change 2*(4*(n+2-3)*((n+2)*(n+2-1)*(n+2-2)*(n+2-3)*p^5/8))/(n^2*s)=
    (1+2/n)*(1+1/n)*(1-1/n)^2*(s*p)^5
  rw [←hs2]
  field_simp
  ring

theorem physicalC4BridgeScale_bound {k : ℕ} (G : StaticParityGraphType V k) (n b : ℝ)
    (hn : 1≤n) (hCard : n=(Fintype.card V:ℝ)) (hb₀ : 0≤b) (hb₁ : b≤1)
    (hX₀ : 0≤scaledObservedDensity G) (hX₁ : scaledObservedDensity G≤2) :
    |2*physicalC4BridgeScale G.1/(n^2*Real.sqrt n)-b^5|≤31*|scaledObservedDensity G-b|+224/n := by
  let x := scaledObservedDensity G
  let t := 1/n
  let a := (1+2/n)*(1+1/n)*(1-1/n)^2
  have hn₀ : 0<n := by linarith
  have t₀ : 0≤t := by positivity
  have t₁ : t≤1 := (div_le_one hn₀).mpr hn
  have hA : a-1=t-3*t^2-t^3+2*t^4 := by dsimp [a,t]; ring
  have hAb : |a-1|≤7/n := by
    rw [hA]
    have h2 : 3*t^2≤3*t := mul_le_mul_of_nonneg_left ((by simpa only [pow_one] using pow_le_pow_of_le_one t₀ t₁ (by decide : 1≤2))) (by norm_num)
    have h3 : t^3≤t := (by simpa only [pow_one] using pow_le_pow_of_le_one t₀ t₁ (by decide : 1≤3))
    have h4 : 2*t^4≤2*t := mul_le_mul_of_nonneg_left ((by simpa only [pow_one] using pow_le_pow_of_le_one t₀ t₁ (by decide : 1≤4))) (by norm_num)
    have h2₀ := pow_nonneg t₀ 2
    have h3₀ := pow_nonneg t₀ 3
    have h4₀ := pow_nonneg t₀ 4
    rw [show 7/n=7*t by unfold t; ring]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hFactors : 0≤x^4+x^3*b+x^2*b^2+x*b^3+b^4 := by positivity
  have hFacLe : x^4+x^3*b+x^2*b^2+x*b^3+b^4≤31 := by
    have h : x^4+x^3*b+x^2*b^2+x*b^3+b^4≤(2:ℝ)^4+2^3*1+2^2*1^2+2*1^3+1^4 := by gcongr
    norm_num at h
    exact h
  have hE : |x^5-b^5|≤31*|x-b| := by
    rw [show x^5-b^5=(x^4+x^3*b+x^2*b^2+x*b^3+b^4)*(x-b) by ring,abs_mul,abs_of_nonneg hFactors]
    exact mul_le_mul_of_nonneg_right hFacLe (abs_nonneg _)
  rw [physicalC4BridgeScale_matches_density G n hn₀ hCard]
  change |a*x^5-b^5|≤_
  rw [show a*x^5-b^5=(x^5-b^5)+(a-1)*x^5 by ring]
  refine (abs_add_le _ _).trans (add_le_add hE ?_)
  rw [abs_mul,abs_of_nonneg (pow_nonneg hX₀ _)]
  refine (mul_le_mul hAb (pow_le_pow_left₀ hX₀ hX₁ 5) (pow_nonneg hX₀ _) (by positivity)).trans_eq ?_
  ring

theorem physicalScaledDensity_bounds {k : ℕ} (G : StaticParityGraphType V k)
    (hn : 4≤(Fintype.card V:ℝ)) (hG : StaticGlobalMainGate G) :
    0≤scaledObservedDensity G ∧ scaledObservedDensity G≤2 := by
  let n := (Fintype.card V:ℝ)
  let N := (Fintype.card (V⊕Bool):ℝ)
  let x := scaledObservedDensity G
  have hN : N=n+2 := by simp [n,N,Fintype.card_sum]
  have hd₀ : 0≤observedDensity G.1 := by
    unfold observedDensity
    change 0≤(∑ x,observedDegree G.1 x)/(N*(N-1))
    apply div_nonneg
    · exact Finset.sum_nonneg (fun _ _=>Finset.sum_nonneg (fun _ _=>by split <;> norm_num))
    · exact mul_nonneg (by linarith) (by linarith)
  have hx₀ : 0≤x := mul_nonneg (Real.sqrt_nonneg _) hd₀
  refine ⟨hx₀,?_⟩
  have hn' : 0<n := by linarith
  have hm : physicalColorCenter G.1=(1-2/n)*x^2 := by
    change (N-4)*observedDensity G.1^2=(1-2/n)*(Real.sqrt n*observedDensity G.1)^2
    rw [hN,mul_pow,Real.sq_sqrt hn'.le]
    field_simp
    ring
  have hscale : 1/2≤1-2/n := by
    have hh : 2/n≤1/2 := (div_le_iff₀ hn').mpr (by linarith)
    linarith
  have hCenter := physicalColorCenter_le_one_of_global G hG
    (by exact_mod_cast (show (2:ℝ)≤Fintype.card V by linarith))
  have hs : (1/2)*x^2≤1 := by
    refine (mul_le_mul_of_nonneg_right hscale (sq_nonneg x)).trans ?_
    rw [←hm]
    exact (le_abs_self _).trans hCenter
  nlinarith

theorem staticCommon_bridgeScale_true_density_L2 {k : ℕ} (P : StaticParityGraphType V k→ℝ)
    (hP : ∀ G,0≤P G) (hMass : ∑ G,P G=1)
    (kept : StaticParityGraphType V k→Bool) (hKeep : ∀ G,kept G=true→StaticGlobalMainGate G)
    (hn : 4≤(Fintype.card V:ℝ)) (b : ℝ) (hb₀ : 0≤b) (hb₁ : b≤1) :
    let n : ℝ := Fintype.card V
    staticCommonGatedMoment P kept (fun G=>|2*physicalC4BridgeScale G.1/(n^2*Real.sqrt n)-b^5|) ≤
      31*Real.sqrt (finiteWeightedMean P (fun G=>(scaledObservedDensity G-b)^2))+224/n := by
  let n : ℝ := Fintype.card V
  refine (staticCommonGatedMoment_mono P hP kept _ (fun G=>31*|scaledObservedDensity G-b|+224/n) ?_).trans ?_
  · intro G hg
    obtain ⟨hX₀,hX₁⟩ := physicalScaledDensity_bounds G hn (hKeep G hg)
    exact physicalC4BridgeScale_bound G n b (by linarith) rfl hb₀ hb₁ hX₀ hX₁
  rw [staticCommonGatedMoment_add,staticCommonGatedMoment_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left (staticCommon_abs_le_true_L2 P hP hMass kept
    (fun G=>scaledObservedDensity G-b)) (by norm_num)) ?_
  have h0 : 0≤224/n := by positivity
  unfold staticCommonGatedMoment
  refine (Finset.sum_le_sum (fun G _=>?_)).trans (show ∑ G,P G*(224/n)≤_ by
    rw [←Finset.sum_mul,hMass,one_mul])
  by_cases hG : kept G=true
  · rw [ite_eq_left hG]
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) h0
  · rw [ite_eq_right hG]
    exact mul_nonneg (hP G) h0

end JSP960.BookPrivateCavity.SameM

