module

public import TrueFourCycleThinActualTicketPrices
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- Relative count of the actual clean trunk catalogue, using a
uniform fresh-row relative width. The terminal common offer is paid
once and the two exits multiply only the earlier k transitions. -/
theorem off_thin_clean_trunk_card_relative
    (N J : ℕ) (G : Graph) (h ε : ℝ) (hh : 0<h) (hε : 0≤ε) (hε' : ε≤1)
    (hRows : ∀ e∈G.toFinset,∀ U : Finset ℕ,U.card≤J →
      |((offThinCleanTrunkRow (liveProposals (physicalCompleteOffers N) G) e U).card:ℝ)-h|≤ε*h)
    (k : ℕ) (e : Edge) (he : e∈G.toFinset) (U : Finset ℕ) (hU : U.card+k≤J) :
    let F := offThinCleanTrunkRoster (liveProposals (physicalCompleteOffers N) G) k e U
    let M := (2:ℝ)^k*h^(k+1)
    |(F.card:ℝ)-M|≤(Real.exp (((k+1:ℕ):ℝ)*ε)-1)*M := by
  intro F M
  have hM : 0<M := by unfold M; positivity
  have hCounts := off_thin_clean_trunk_count_bounds N J G (h*(1-ε)) (h*(1+ε))
    (mul_nonneg hh.le (sub_nonneg.mpr hε')) (by positivity)
    (fun f hf V hV=>by
      have h := abs_le.mp (hRows f hf V hV)
      constructor <;> nlinarith only [h.1,h.2]) k e he U hU
  have hFactor (u : ℝ) : (2*(h*u))^k*(h*u)=M*u^(k+1) := by
    unfold M
    rw [mul_pow,mul_pow,pow_succ h,pow_succ u]
    ring
  rw [hFactor,hFactor] at hCounts
  have hLo : (1-ε)^(k+1)≤(F.card:ℝ)/M :=
    (le_div_iff₀ hM).mpr (by simpa only [mul_comm] using hCounts.1)
  have hHi : (F.card:ℝ)/M≤(1+ε)^(k+1) :=
    (div_le_iff₀ hM).mpr (by simpa only [mul_comm] using hCounts.2)
  have H := mul_le_mul_of_nonneg_right (relative_book_error hε hε' hLo hHi) hM.le
  have hRatio : (F.card:ℝ)/M-1=((F.card:ℝ)-M)/M := by
    rw [sub_div,div_self hM.ne']
  rw [hRatio,abs_div,abs_of_pos hM,div_mul_cancel₀ _ hM.ne'] at H
  exact H

/-- Three counted levels can be multiplied because each of their
dependent fibres is priced simultaneously at the same host. -/
theorem off_thin_three_finite_counts
    {A : Type*} [Fintype A] {B : A→Type*} [∀ a,Fintype (B a)]
    {C : (a : A)→B a→Type*} [∀ a b,Fintype (C a b)]
    {D : (a : A)→(b : B a)→C a b→Type*} [∀ a b c,Fintype (D a b c)]
    (A₀ C₀ D₀ εA εC εD : ℝ)
    (hA₀ : 0≤A₀) (hC₀ : 0≤C₀) (hD₀ : 0≤D₀)
    (hεA : 0≤εA) (hεC : 0≤εC) (hεD : 0≤εD)
    (_hεA' : εA≤1) (hεC' : εC≤1) (hεD' : εD≤1)
    (hA : |(Fintype.card A:ℝ)-A₀|≤εA*A₀)
    (hB : ∀ a,Fintype.card (B a)=6)
    (hC : ∀ a b,|(Fintype.card (C a b):ℝ)-C₀|≤εC*C₀)
    (hD : ∀ a b c,|(Fintype.card (D a b c):ℝ)-D₀|≤εD*D₀) :
    let M := 6*A₀*C₀*D₀
    let ε := (1+εA)*(1+εC)*(1+εD)-1
    |(Fintype.card (Σ a : A,Σ b : B a,Σ c : C a b,D a b c):ℝ)-M|≤ε*M := by
  intro M ε
  let U (a : A) (b : B a) := ∑ c : C a b,(Fintype.card (D a b c):ℝ)
  let V (a : A) := ∑ b : B a,U a b
  let CLo := (1-εC)*C₀
  let CHi := (1+εC)*C₀
  let DLo := (1-εD)*D₀
  let DHi := (1+εD)*D₀
  have hCLo : 0≤CLo := mul_nonneg (sub_nonneg.mpr hεC') hC₀
  have hDLo : 0≤DLo := mul_nonneg (sub_nonneg.mpr hεD') hD₀
  have hUL (a : A) (b : B a) : CLo*DLo≤U a b := by
    have h₁ : CLo≤(Fintype.card (C a b):ℝ) := by have h := (abs_le.mp (hC a b)).1; unfold CLo; nlinarith
    have h₂ : ∀ c : C a b,DLo≤(Fintype.card (D a b c):ℝ) := by
      intro c
      have h := (abs_le.mp (hD a b c)).1
      unfold DLo
      nlinarith
    calc
      _ ≤ (Fintype.card (C a b):ℝ)*DLo := mul_le_mul_of_nonneg_right h₁ hDLo
      _ = ∑ _c : C a b,DLo := by simp [nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum (fun c _=>h₂ c)
  have hUH (a : A) (b : B a) : U a b≤CHi*DHi := by
    have h₁ : (Fintype.card (C a b):ℝ)≤CHi := by have h := (abs_le.mp (hC a b)).2; unfold CHi; nlinarith
    have h₂ : ∀ c : C a b,(Fintype.card (D a b c):ℝ)≤DHi := by
      intro c
      have h := (abs_le.mp (hD a b c)).2
      unfold DHi
      nlinarith
    calc
      _ ≤ ∑ _c : C a b,DHi := Finset.sum_le_sum (fun c _=>h₂ c)
      _ = (Fintype.card (C a b):ℝ)*DHi := by simp [nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right h₁ (by unfold DHi; positivity)
  have hVL (a : A) : 6*(CLo*DLo)≤V a := by
    have h := Finset.sum_le_sum (s:=Finset.univ) (fun b _=>hUL a b)
    simpa only [V,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,hB,Nat.cast_ofNat] using h
  have hVH (a : A) : V a≤6*(CHi*DHi) := by
    have h := Finset.sum_le_sum (s:=Finset.univ) (fun b _=>hUH a b)
    simpa only [V,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,hB,Nat.cast_ofNat] using h
  let T := (Fintype.card (Σ a : A,Σ b : B a,Σ c : C a b,D a b c):ℝ)
  have hT : T=∑ a,V a := by
    unfold T V U
    simp only [Fintype.card_sigma,Nat.cast_sum]
  have hL : (1-εA)*A₀*(6*(CLo*DLo))≤T := by
    have h₁ : (1-εA)*A₀≤(Fintype.card A:ℝ) := by have h := (abs_le.mp hA).1; nlinarith
    calc
      _ ≤ (Fintype.card A:ℝ)*(6*(CLo*DLo)) :=
        mul_le_mul_of_nonneg_right h₁ (mul_nonneg (by norm_num) (mul_nonneg hCLo hDLo))
      _ = ∑ _a : A,6*(CLo*DLo) := by simp [nsmul_eq_mul]
      _ ≤ _ := by rw [hT]; exact Finset.sum_le_sum (fun a _=>hVL a)
  have hH : T≤(1+εA)*A₀*(6*(CHi*DHi)) := by
    have h₁ : (Fintype.card A:ℝ)≤(1+εA)*A₀ := by have h := (abs_le.mp hA).2; nlinarith
    calc
      _ ≤ ∑ _a : A,6*(CHi*DHi) := by rw [hT]; exact Finset.sum_le_sum (fun a _=>hVH a)
      _ = (Fintype.card A:ℝ)*(6*(CHi*DHi)) := by simp [nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right h₁ (by unfold CHi DHi; positivity)
  have hErr : 1-ε≤(1-εA)*(1-εC)*(1-εD) := by
    unfold ε
    have h : 0≤εA*εC+εA*εD+εC*εD := by positivity
    nlinarith only [h]
  have hL' := (mul_le_mul_of_nonneg_right hErr (by unfold M; positivity)).trans
    (show ((1-εA)*(1-εC)*(1-εD))*M≤T by
      convert hL using 1
      unfold CLo DLo M
      ring)
  have hH' : T≤(1+ε)*M := by
    convert hH using 1
    unfold ε M CHi DHi
    ring
  change |T-M|≤ε*M
  exact abs_le.mpr ⟨by linarith only [hL'],by linarith only [hH']⟩

/-- Price the entire independent ticket carrier from the actual
trunk, every actual link rim, and every terminal mark fibre. -/
theorem off_thin_positive_fresh_tickets_relative
    (N : ℕ) (G : Graph) (e : Edge) (k a b : ℕ)
    (hSort : ∀ f∈G.toFinset,f.1<f.2)
    (h d εA εC εD : ℝ) (hh : 0<h) (hd : 0<d)
    (hεA : 0≤εA) (hεC : 0≤εC) (hεD : 0≤εD)
    (hεA' : εA≤1) (hεC' : εC≤1) (hεD' : εD≤1)
    (hA : |(Fintype.card (OffThinActualTrunk N G e k):ℝ)-(2:ℝ)^k*h^(k+1)|≤
      εA*((2:ℝ)^k*h^(k+1)))
    (hC : ∀ (c : OffThinActualTrunk N G e k) (p : ↥(offThinTrunkPorts N G e k c)),
      |((offThinTrunkPortRims N G e k (a+b) hSort c p).card:ℝ)-h^(a+b)/d|≤εC*(h^(a+b)/d))
    (hD : ∀ (c : OffThinActualTrunk N G e k) (p : ↥(offThinTrunkPorts N G e k c))
      (R : ↥(offThinTrunkPortRims N G e k (a+b) hSort c p)),
      |((offThinTrunkRimFreshTips c p.val.1 p.val.2.1 a R.val).card:ℝ)-h|≤εD*h) :
    let M := (6*h/d)*h^(k+a+b+1)*2^k
    let ε := (1+εA)*(1+εC)*(1+εD)-1
    |(Fintype.card (OffThinPositiveFreshTickets N G e k a b hSort):ℝ)-M|≤ε*M := by
  intro M ε
  have hP := off_thin_three_finite_counts
    (A:=OffThinActualTrunk N G e k) (B:=fun c=>↥(offThinTrunkPorts N G e k c))
    (C:=fun c p=>↥(offThinTrunkPortRims N G e k (a+b) hSort c p))
    (D:=fun c p R=>↥(offThinTrunkRimFreshTips c p.val.1 p.val.2.1 a R.val))
    ((2:ℝ)^k*h^(k+1)) (h^(a+b)/d) h εA εC εD (by positivity) (by positivity) hh.le
    hεA hεC hεD hεA' hεC' hεD' hA
    (fun c=>by simpa using off_thin_trunk_ports_card N G e k c)
    (fun c p=>by simpa using hC c p) (fun c p R=>by simpa using hD c p R)
  have hTerms : 6*((2:ℝ)^k*h^(k+1))*(h^(a+b)/d)*h=M := by
    unfold M
    rw [show k+a+b+1=(k+1)+(a+b) by omega,pow_add h (k+1) (a+b)]
    ring
  simpa only [OffThinPositiveFreshTickets,hTerms] using hP

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
