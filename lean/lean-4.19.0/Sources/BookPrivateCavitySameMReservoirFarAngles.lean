module

public import BookPrivateCavitySameMReservoirGaussianIntegralLimit
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.Reservoir
open scoped BigOperators
variable {E K : Type*} [DecidableEq E] [DecidableEq K]

theorem reservoir_coordinate_contract_k (Δ : ℕ) (L : Finset E) (A : Finset K) (C : K→Finset E)
    (z : E→ℂ) (a k : ℝ) (ha : 0≤a) (hk : 0≤k) (hk' : k≤1/4) (hA : Admissible Δ L A C)
    (hsmall : a*(1+(Δ:ℝ))≤k/64) (hz : ∀ x,‖z x‖≤a)
    (v : E) (hv : v∈L) (hF : Compatible A C {v}) (y : ℂ) (hy : ‖y‖≤a)
    (hbase : ‖1+y‖≤(1-k*a)*‖1+z v‖) :
    ‖partition L A C (Function.update z v y)/partition L A C z‖≤1-k*a/2 := by
  let r := partition L A C (Function.update z v y)/partition L A C z
  let f := r*((1+z v)/(1+y))
  have ha' : a≤1/256 := by nlinarith [mul_nonneg ha (show (0:ℝ)≤Δ by positivity)]
  have hΔ : a*(Δ:ℝ)≤k/64 := by nlinarith
  have hZ : ‖y-z v‖≤2*a := (norm_sub_le _ _).trans (by linarith [hz v])
  have hFcoef : 0≤8*a*(Δ:ℝ) := by positivity
  have hf : ‖f-1‖≤k*a/4 := by
    have hsmall' : a*(1+(Δ:ℝ))≤1/16 := by linarith
    have haux := reservoir_coordinate_ratio Δ L A C z a ha hA hsmall' hz v hv hF y hy
    have h1 := haux.trans (mul_le_mul_of_nonneg_left hZ hFcoef)
    have h2 := mul_le_mul_of_nonneg_right hΔ ha
    change ‖f-1‖≤8*a*(Δ:ℝ)*(2*a) at h1
    nlinarith only [h1,h2]
  have hf' : ‖f‖≤1+k*a/4 := by
    have h := norm_add_le (f-1) (1:ℂ)
    have he : f-1+1=f := by ring
    rw [he,norm_one] at h
    linarith
  have hn (s : ℂ) (h : ‖s‖≤a) : 0<‖1+s‖ := by
    have h' := norm_sub_le (1+s) s
    have he : (1:ℂ)+s-s=1 := by ring
    rw [he,norm_one] at h'
    linarith
  have hre : r=f*((1+y)/(1+z v)) := by
    unfold f
    field_simp [norm_pos_iff.mp (hn _ hy),norm_pos_iff.mp (hn _ (hz v))]
  change ‖r‖≤_
  rw [hre,norm_mul,norm_div]
  have hind : ‖1+y‖/‖1+z v‖≤1-k*a := (div_le_iff₀ (hn _ (hz v))).mpr hbase
  have h₂ := mul_le_mul hf' hind (div_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
  have h₂' : (1+k*a/4)*(1-k*a)≤1-k*a/2 := by nlinarith [sq_nonneg (k*a),mul_nonneg hk ha]
  exact h₂.trans h₂'

theorem reservoir_replaceOn_contract_k (Δ : ℕ) (L : Finset E) (A : Finset K) (C : K→Finset E)
    (z w : E→ℂ) (a k : ℝ) (ha : 0≤a) (hk : 0≤k) (hk' : k≤1/4) (hA : Admissible Δ L A C)
    (hsmall : a*(1+(Δ:ℝ))≤k/64) (hz : ∀ x,‖z x‖≤a) (hw : ∀ x,‖w x‖≤a)
    (P : Finset E) (hP : P⊆L) (hFeas : ∀ x∈P,Compatible A C {x})
    (hcontr : ∀ x∈P, ‖1+w x‖≤(1-k*a)*‖1+z x‖) :
    ‖partition L A C (replaceOn z w P)/partition L A C z‖≤(1-k*a/2)^P.card := by
  have ha': a≤1/256 := by nlinarith [mul_nonneg ha (show (0:ℝ)≤Δ by positivity)]
  have hPos : 0≤1-k*a/2 := by nlinarith [mul_le_mul_of_nonneg_right hk' ha]
  have hnz (q : E→ℂ) (hq : ∀ x,‖q x‖≤a) : partition L A C q≠0 :=
    (reservoir_complex_zero_free Δ L A C q a ha hA (by linarith) hq).1
  induction P using Finset.induction_on with
  | empty =>
      have h0 : replaceOn z w ∅=z := by funext i; simp [replaceOn]
      rw [h0,div_self (hnz _ hz)]
      simp
  | insert v P hv ih =>
      let z' := replaceOn z w P
      have hz' (x : E) : ‖z' x‖≤a := by
        unfold z'
        unfold replaceOn
        split
        · exact hw x
        · exact hz x
      have hv' : z' v=z v := by simp [z',replaceOn,hv]
      have hPv : v∈insert v P := Finset.mem_insert_self _ _
      have hC : ‖1+w v‖≤(1-k*a)*‖1+z' v‖ := by rw [hv']; exact hcontr v hPv
      have h1 := reservoir_coordinate_contract_k Δ L A C z' a k ha hk hk' hA hsmall hz' v (hP hPv)
        (hFeas v hPv) (w v) (hw v) hC
      have h2 := ih (fun x hx => hP (Finset.mem_insert_of_mem hx))
        (fun x hx => hFeas x (Finset.mem_insert_of_mem hx))
        (fun x hx => hcontr x (Finset.mem_insert_of_mem hx))
      have he : partition L A C (replaceOn z w (insert v P))/partition L A C z =
          (partition L A C (Function.update z' v (w v))/partition L A C z')*
          (partition L A C z'/partition L A C z) := by
        rw [replaceOn_insert]
        field_simp [hnz _ hz',hnz _ hz]
        rfl
      rw [he,norm_mul,Finset.card_insert_of_not_mem hv,pow_succ,mul_comm]
      exact mul_le_mul h2 h1 (norm_nonneg _) (pow_nonneg hPos _)

private theorem one_factor_far (a k : ℝ) (t : ℂ) (ha : 0≤a) (ha' : a≤1/16)
    (hk : 0≤k) (ht : ‖t‖=a) (hRe : t.re≤(1-4*k)*a) :
    ‖1+t‖≤(1-k*a)*‖1+(a:ℂ)‖ := by
  have hT : ‖1+t‖^2=1+a^2+2*t.re := by
    have hh : ‖1+t‖^2=1+‖t‖^2+2*t.re := by
      simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.one_re,Complex.add_im,Complex.one_im]
      ring
    rwa [ht] at hh
  have hbase : ‖1+(a:ℂ)‖=1+a := by
    have hx : 1+(a:ℂ)=((1+a:ℝ):ℂ) := by push_cast; rfl
    rw [hx,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  rw [hbase]
  have hh : (1+a)^2 ≤ (2:ℝ) := by nlinarith [mul_nonneg ha (show 0≤(1/16:ℝ)-a by linarith)]
  have hm := mul_le_mul_of_nonneg_left hh (show 0≤2*k*a by positivity)
  have h : ‖1+t‖^2≤(1-2*k*a)*(1+a)^2 := by nlinarith only [hT,hRe,hm,mul_nonneg hk ha]
  have hK : 1-2*k*a≤(1-k*a)^2 := by nlinarith [sq_nonneg (k*a)]
  have h' := h.trans (mul_le_mul_of_nonneg_right hK (sq_nonneg (1+a)))
  have hkpos : 0≤1-k*a := by
    have hlo : -a≤t.re := by rw [←ht]; exact (abs_le.mp (Complex.abs_re_le_norm t)).1
    nlinarith only [hlo,hRe,ha']
  have h'' : ‖1+t‖^2≤((1-k*a)*(1+a))^2 := by simpa only [mul_pow] using h'
  have hN : 0≤(1-k*a)*(1+a) := mul_nonneg hkpos (by positivity)
  simpa only [abs_of_nonneg (norm_nonneg (1+t)),abs_of_nonneg hN] using sq_le_sq.mp h''

theorem logActivity_far_base
    (Δ : ℕ) (L : Finset E) (A : Finset K) (C : K→Finset E)
    (a k : ℝ) (ha : 0≤a) (hk : 0≤k) (hk' : k≤1/4) (hA : Admissible Δ L A C)
    (hsmall : a*(1+(Δ:ℝ))≤k/64) (hF : ∀ v∈L,Compatible A C {v})
    (t : ℂ) (ht : ‖t‖=a) (hRe : t.re≤(1-4*k)*a) :
    ‖partition L A C (fun _ => t)/partition L A C (fun _ => (a:ℂ))‖≤Real.exp (-k*a/2*(L.card:ℝ)) := by
  have ha' : a≤1/16 := by nlinarith [mul_nonneg ha (show (0:ℝ)≤Δ by positivity)]
  have h := reservoir_replaceOn_contract_k Δ L A C (fun _ => (a:ℂ)) (fun _ => t) a k ha hk hk' hA
    hsmall (fun _ => by simp [Complex.norm_real,abs_of_nonneg ha]) (fun _ => ht.le)
    L (Finset.Subset.refl _) hF (fun _ _ => one_factor_far a k t ha ha' hk ht hRe)
  have he : partition L A C (replaceOn (fun _ => (a:ℂ)) (fun _ => t) L)=partition L A C (fun _ => t) := by
    apply partition_congr_activity
    intro x hx
    simp [replaceOn,hx]
  rw [he] at h
  apply h.trans
  conv_rhs => rw [mul_comm,Real.exp_nat_mul]
  have h0 : 0≤1-k*a/2 := by nlinarith [mul_le_mul_of_nonneg_right hk' ha]
  exact pow_le_pow_left₀ h0 (by linarith [Real.add_one_le_exp (-k*a/2)]) _

theorem centeredCharacteristic_far_angle
    (Δ : ℕ) (L : Finset E) (A : Finset K) (C : K→Finset E)
    (a δ μ : ℝ) (ha : 0≤a) (hδ : 0<δ) (hδπ : δ≤Real.pi) (hA : Admissible Δ L A C)
    (hsmall : a*(1+(Δ:ℝ))≤(1-Real.cos δ)/512) (hF : ∀ v∈L,Compatible A C {v})
    (θ : ℝ) (hθ : δ≤|θ|) (hθπ : |θ|≤Real.pi) :
    ‖centeredCharacteristic (logActivityPartition L A C (a:ℂ)) μ θ‖≤
      Real.exp (-(1-Real.cos δ)*a/16*(L.card:ℝ)) := by
  let k := (1-Real.cos δ)/8
  have hCos : Real.cos δ≤1 := Real.cos_le_one δ
  have hCos' : -1≤Real.cos δ := Real.neg_one_le_cos δ
  have hk : 0≤k := by dsimp [k]; linarith
  have hk' : k≤1/4 := by dsimp [k]; linarith
  have hsmall' : a*(1+(Δ:ℝ))≤k/64 := by dsimp [k]; linarith
  let t : ℂ := (a:ℂ)*Complex.exp (Complex.I*θ)
  have ht : ‖t‖=a := by
    simp [t,norm_mul,Complex.norm_real,abs_of_nonneg ha,Complex.norm_exp,Complex.mul_re]
  have hc : Real.cos θ≤Real.cos δ := by
    rw [←Real.cos_abs θ]
    exact Real.strictAntiOn_cos.antitoneOn ⟨hδ.le,hδπ⟩ ⟨abs_nonneg _,hθπ⟩ hθ
  have htr : t.re=a*Real.cos θ := by
    unfold t
    rw [mul_comm Complex.I]
    simp [Complex.mul_re,Complex.exp_ofReal_mul_I_re]
  have htRe : t.re≤(1-4*k)*a := by
    rw [htr]
    have h := mul_le_mul_of_nonneg_left hc ha
    have h' := mul_le_mul_of_nonneg_left hCos ha
    dsimp [k]
    nlinarith only [h,h']
  have h := logActivity_far_base Δ L A C a k ha hk hk' hA hsmall' hF t ht htRe
  unfold centeredCharacteristic logActivityPartition
  rw [Complex.exp_zero,mul_one,norm_mul,Complex.norm_exp,show (-(μ:ℂ)*Complex.I*θ).re=0 by
    simp [Complex.mul_re,Complex.mul_im],Real.exp_zero,one_mul]
  change ‖partition L A C (fun _ => t)/partition L A C (fun _ => (a:ℂ))‖≤_
  apply h.trans
  apply le_of_eq
  congr 1
  unfold k
  ring

end JSP960.BookPrivateCavity.SameM.Reservoir
