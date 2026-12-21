module

public import BookPrivateCavitySameMReservoirParityCountLimit
public import BookPrivateCavitySameMReservoirCropReady
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM.Reservoir
open Classical Filter
open scoped Topology BigOperators

theorem polynomially_rare_exp_from_growth (N : ℕ→ℕ) (hN : Tendsto (fun n => (N n:ℝ)) atTop atTop)
    (x : ℕ→ℝ) (c p : ℝ) (hc : 0<c) (hp : 0<p)
    (hx : ∀ᶠ n in atTop,c*((N n:ℝ)^p)≤x n) :
    ∀ᶠ n in atTop,Real.exp (-x n)≤1/(N n:ℝ)^4 := by
  have ht := (rpow_stretch_exp_to_zero c p 4 hc hp).comp hN
  have ht' := ht.eventually_le_const (show (0:ℝ)<1 by norm_num)
  have hNN := hN.eventually_ge_atTop 1
  filter_upwards [ht',hx,hNN] with n h hX hNN
  simp only [Function.comp_apply,show (4:ℝ)=(4:ℕ) by norm_num,Real.rpow_natCast] at h
  apply (le_div_iff₀ (by positivity : 0<(N n:ℝ)^4)).mpr
  calc
    _ ≤ Real.exp (-c*((N n:ℝ)^p))*(N n:ℝ)^4 :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (by positivity)
    _ ≤ _ := by simpa only [mul_comm] using h

theorem variance_width_le_vertices {E K : Type*} [DecidableEq E] [DecidableEq K]
    (L : Finset E) (A : Finset K) (C : K→Finset E) (Δ : ℕ) (a n : ℝ)
    (ha : 0≤a) (hA : Admissible Δ L A C)
    (hsmall : Real.exp 1*a*(1+(Δ:ℝ))≤1/16)
    (hprec : (Real.exp 1)^2*a*(Δ:ℝ)≤1/128)
    (hF : ∀ v∈L,Compatible A C {v}) (hL : (L.card:ℝ)≤n^2) (hn : 0≤n) (haHalf : a≤1/2) :
    Real.sqrt (ordinaryVariance L A C a)≤n := by
  have hVar := (ordinaryVariance_scale Δ L A C a ha hA hsmall hprec hF).2
  have hUV : ordinaryVariance L A C a≤n^2 := by
    have hh := mul_le_mul_of_nonneg_right hL (show 0≤2*a by positivity)
    nlinarith [mul_nonneg (show 0≤1-2*a by linarith) (sq_nonneg n)]
  exact (Real.sqrt_le_sqrt hUV).trans_eq (by rw [Real.sqrt_sq hn])

set_option maxHeartbeats 1200000 in
theorem relative_parity_count_from_physical_growth
    {E K V : ℕ→Type*} [∀n,DecidableEq (E n)] [∀n,DecidableEq (K n)]
    [∀n,DecidableEq (V n)] [∀n,Fintype (V n)]
    (L : ∀n,Finset (E n)) (A : ∀n,Finset (K n)) (C : ∀n,K n→Finset (E n))
    (u v : ∀n,E n→V n) (p : ∀n,Finset (V n)) (Δ t : ℕ→ℕ) (a B : ℕ→ℝ)
    (hN : ∀n,2≤Fintype.card (V n)) (hNinf : Tendsto (fun n => (Fintype.card (V n):ℝ)) atTop atTop)
    (hUV : ∀n e,e∈L n → u n e≠v n e) (hEven : ∀n,(p n).card%2=0)
    (hCross : ∀n (S : Finset (V n)), B n*((min S.card (Fintype.card (V n)-S.card):ℕ):ℝ)≤
        ((crossingSet (L n) (u n) (v n) S).card:ℝ))
    (D : ℕ→ℝ) (hNon : ∀n (S : Finset (V n)),
      D n≤(((L n)\crossingSet (L n) (u n) (v n) S).card:ℝ))
    (hRare : ∃ c p : ℝ,0<c ∧ 0<p ∧
      (∀ᶠ n in atTop,c*((Fintype.card (V n):ℝ)^p)≤a n*B n ∧
        c*((Fintype.card (V n):ℝ)^p)≤a n*D n))
    (ha : ∀n,0<a n) (haHalf : ∀n,a n≤1/2)
    (hL : ∀n,0<(L n).card) (hL₂ : ∀n,((L n).card:ℝ)≤(Fintype.card (V n):ℝ)^2)
    (ht : ∀n,t n≤(L n).card) (hA : ∀n,Admissible (Δ n) (L n) (A n) (C n))
    (hF : ∀n v,v∈L n → Compatible (A n) (C n) {v})
    (hsmall : ∀n,Real.exp 1*a n*(1+(Δ n:ℝ))≤1/16)
    (hprec : ∀n,(Real.exp 1)^2*a n*(Δ n:ℝ)≤1/128)
    (hMean : ∀n,ordinaryMean (L n) (A n) (C n) (a n)=(t n:ℝ))
    (hMass : Tendsto (fun n => ((L n).card:ℝ)*a n) atTop atTop)
    (δ : ℝ) (hδ : 0<δ) (hδπ : δ≤Real.pi) (hδC : 128*Real.exp 1*δ≤1/4)
    (hFar : ∀n,a n*(1+(Δ n:ℝ))≤(1-Real.cos δ)/512) :
    ∀ᶠ n in atTop,
      let c := (3/2:ℝ)/(Fintype.card (V n→Bool))
      let T := ((exactRoster (L n) (A n) (C n) (t n)).card:ℝ)
      let P := ((exactParityRoster (L n) (A n) (C n) (t n) (fun e=>{u n e,v n e}) (p n)).card:ℝ)
      c*T≤P ∧ P≤2*c*T := by
  have hasMax (n : ℕ) : ∃ S₀ : Finset (V n),∀ S : Finset (V n),
      (crossingSet (L n) (u n) (v n) S).card≤(crossingSet (L n) (u n) (v n) S₀).card := by
    obtain ⟨S₀,_,hS₀⟩ := Finset.exists_max_image (Finset.univ : Finset (Finset (V n)))
      (fun S => (crossingSet (L n) (u n) (v n) S).card) ⟨∅,Finset.mem_univ _⟩
    exact ⟨S₀,fun S => hS₀ S (Finset.mem_univ _)⟩
  choose S₀ hMax using hasMax
  let b (n : ℕ) := Real.sqrt (ordinaryVariance (L n) (A n) (C n) (a n))
  let D' (n : ℕ) := (((L n)\crossingSet (L n) (u n) (v n) (S₀ n)).card:ℝ)
  let N (n : ℕ) := Fintype.card (V n)
  obtain ⟨c,powc,hc,hp,hGrowth⟩ := hRare
  have hb (n : ℕ) : 0≤b n ∧ b n≤(N n:ℝ) :=
    ⟨Real.sqrt_nonneg _,variance_width_le_vertices (L n) (A n) (C n) (Δ n) (a n) (N n)
      (ha n).le (hA n) (hsmall n) (hprec n) (hF n) (hL₂ n) (by positivity) (haHalf n)⟩
  have hX : ∀ᶠ n in atTop,Real.exp (-(a n/8*B n))≤1/(N n:ℝ)^4 := by
    apply polynomially_rare_exp_from_growth N hNinf (fun n=>a n/8*B n) (c/8) powc (by positivity) hp
    have h := hGrowth
    filter_upwards [h] with n hn
    linarith only [hn.1,show c/8*((N n:ℝ)^powc)=c*((N n:ℝ)^powc)/8 by ring,
      show a n/8*B n=a n*B n/8 by ring]
  have hY : ∀ᶠ n in atTop,Real.exp (-(a n/24*B n))≤1/(N n:ℝ)^4 := by
    apply polynomially_rare_exp_from_growth N hNinf (fun n=>a n/24*B n) (c/24) powc (by positivity) hp
    filter_upwards [hGrowth] with n hn
    linarith only [hn.1,show c/24*((N n:ℝ)^powc)=c*((N n:ℝ)^powc)/24 by ring,
      show a n/24*B n=a n*B n/24 by ring]
  have hZ : ∀ᶠ n in atTop,Real.exp (-(a n/24*D' n))≤1/(N n:ℝ)^4 := by
    apply polynomially_rare_exp_from_growth N hNinf (fun n=>a n/24*D' n) (c/24) powc (by positivity) hp
    filter_upwards [hGrowth] with n hn
    have hDD : D n≤D' n := hNon n (S₀ n)
    have he := mul_le_mul_of_nonneg_left hDD (ha n).le
    linarith only [hn.2,he,show c/24*((N n:ℝ)^powc)=c*((N n:ℝ)^powc)/24 by ring,
      show a n/24*D' n=a n*D' n/24 by ring]
  have hEnt := scaled_entropy_of_powers N b
      (fun n=>Real.exp (-(a n/8*B n))) (fun n=>Real.exp (-(a n/24*B n)))
      (fun n=>Real.exp (-(a n/24*D' n))) hN hNinf hb
      (fun n=>⟨(Real.exp_pos _).le,(Real.exp_pos _).le,(Real.exp_pos _).le⟩)
      (by filter_upwards [hX,hY,hZ] with n hx hy hz; exact ⟨hx,hy,hz⟩)
  have hLim := ternary_reservoir_even_parity_uniform L A C u v hUV p S₀ hEven
    (fun n => (show 0<2 by norm_num).trans_le (hN n)) B hMax hCross Δ t a ha hL ht hA hF hsmall hprec hMean hMass δ hδ hδπ hδC hFar (by simpa only [neg_mul] using hEnt) 
  exact exactParity_count_bounds_from_limit L A C t (fun n e=>{u n e,v n e}) p a
    (Eventually.of_forall fun n => (ha n).ne') hLim

end JSP960.BookPrivateCavity.SameM.Reservoir

