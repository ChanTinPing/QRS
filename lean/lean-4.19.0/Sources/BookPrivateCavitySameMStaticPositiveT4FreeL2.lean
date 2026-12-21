module

public import BookPrivateCavitySameMStaticDualMomentEndpoint
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators
theorem t4BookOverlap_scale (n : ℝ) (hn : 1≤n) (v e t δ : ℕ)
    (hv : 2*(v:ℝ)=(e:ℝ)+8) (ht : 1≤t) (hδ : δ≤1)
    (htv : t≤v) (he : 2*(t-1)+δ≤e) :
    (n:ℝ)^(v-t)*(1/Real.sqrt n)^(e-2*(t-1)-δ)/(n^4)≤n^(-1/2:ℝ) := by
  have hn₀ : 0<n := by linarith
  have hT : (1:ℝ)≤t := by exact_mod_cast ht
  have hDelta : (δ:ℝ)≤1 := by exact_mod_cast hδ
  have he₁ : 2*(t-1)≤e := by omega
  have he₂ : δ≤e-2*(t-1) := by omega
  have hIndex : ((v-t:ℕ):ℝ) - (1/2:ℝ)*((e-2*(t-1)-δ:ℕ):ℝ)-4 ≤ -1/2 := by
    push_cast [Nat.cast_sub htv,Nat.cast_sub he₂,Nat.cast_sub he₁,Nat.cast_sub ht]
    linarith
  rw [one_div,Real.sqrt_eq_rpow,←Real.rpow_neg hn₀.le]
  rw [←show n^((v-t:ℕ):ℝ)=n^(v-t) by rw [Real.rpow_natCast],
    ←show (n^(-(1/2:ℝ)))^((e-2*(t-1)-δ:ℕ):ℝ)=(n^(-(1/2:ℝ)))^(e-2*(t-1)-δ) by rw [Real.rpow_natCast],
    ←show n^(4:ℝ)=n^4 by rw [←show ((4:ℕ):ℝ)=4 by norm_num,Real.rpow_natCast],←Real.rpow_mul hn₀.le,←Real.rpow_add hn₀,←Real.rpow_sub hn₀]
  apply Real.rpow_le_rpow_of_exponent_le hn
  linarith

section
variable {U W V : Type*} [Fintype U] [Fintype W] [Fintype V] [DecidableEq W] [DecidableEq V]
theorem t4BookOverlap_normalized_second_term
    (w : (U↪V)×(W↪V)→ℝ) (hw : ∀ p,0≤w p)
    (C : ℝ) (hC : 0≤C) (e δ : ℕ) (hδ : δ≤1) (hn : 1≤Fintype.card V)
    (hE : 2*((Fintype.card U:ℝ)+(Fintype.card W:ℝ))=(e:ℝ)+8)
    (he : 2*(Fintype.card W-1)+δ≤e)
    (hBound : ∀ c : @ExactPositiveOverlapChart U W, ∀ p : ExactPositiveOverlapCell (V:=V) c,
      c.1.Nonempty → w p.1.1 ≤ C*(1/Real.sqrt (Fintype.card V))^(e-2*(c.1.card-1)-δ)) :
    let n : ℝ := Fintype.card V
    letI : Fintype (@ExactPositiveOverlapChart U W) := Fintype.ofFinite _
    (∑ p : (U↪V)×(W↪V), (if (exactPositiveOverlapChart p.1 p.2).1.Nonempty then w p else 0))/n^4 ≤
      (Fintype.card (@ExactPositiveOverlapChart U W):ℝ)*C*n^(-1/2:ℝ) := by
  classical
  letI : Fintype (@ExactPositiveOverlapChart U W) := Fintype.ofFinite _
  let n : ℝ := Fintype.card V
  let Q (c : @ExactPositiveOverlapChart U W) := C*(1/Real.sqrt n)^(e-2*(c.1.card-1)-δ)
  let hq (c : @ExactPositiveOverlapChart U W) : ℝ :=
    if c.1.Nonempty then ((Fintype.card V)^(Fintype.card U+Fintype.card W-c.1.card):ℕ)*Q c else 0
  have hn' : 1≤n := by dsimp [n]; exact_mod_cast hn
  calc
    _ ≤ (∑ c,hq c)/n^4 := div_le_div_of_nonneg_right
      (exactPositiveOverlapCell_weight_sum w hw Q (fun _=>by unfold Q; positivity) hBound) (by positivity)
    _ ≤ ∑ _c : @ExactPositiveOverlapChart U W,C*n^(-1/2:ℝ) := by
      rw [Finset.sum_div]
      apply Finset.sum_le_sum
      intro c _
      by_cases hc : c.1.Nonempty
      · have h₁ : 1≤c.1.card := Finset.Nonempty.card_pos hc
        have h₂ : c.1.card≤Fintype.card W := Finset.card_le_univ _
        have h₃ : 2*(c.1.card-1)+δ≤e := by omega
        have h := t4BookOverlap_scale n hn' (Fintype.card U+Fintype.card W) e c.1.card δ
          (by push_cast; exact hE) h₁ hδ (by omega) h₃
        simp only [hq,hc,if_true,Nat.cast_pow]
        change n^(Fintype.card U+Fintype.card W-c.1.card)*Q c/n^4≤_
        unfold Q
        rw [show n^(Fintype.card U+Fintype.card W-c.1.card)*(C*(1/Real.sqrt n)^(e-2*(c.1.card-1)-δ))/n^4=
          C*(n^(Fintype.card U+Fintype.card W-c.1.card)*(1/Real.sqrt n)^(e-2*(c.1.card-1)-δ)/n^4) by ring]
        exact mul_le_mul_of_nonneg_left h hC
      · simp only [hq,hc,if_false,zero_div]
        positivity
    _ = _ := by simp [n,nsmul_eq_mul,mul_assoc]

end
theorem t4BookTemplate_scale (n : ℝ) (hn : 0<n) (v e : ℕ)
    (h : (v:ℝ)=(e:ℝ)/2+2) :
    n^v*n^(-(e:ℝ)/2)=n^(2:ℝ) := by
  rw [←Real.rpow_natCast,←Real.rpow_add hn]
  congr 1
  linarith

set_option maxHeartbeats 750000 in
theorem t4BookFixedTemplate_L2_from_relative_queries
    {U V Ω : Type*} [Fintype U] [Fintype V] [Fintype Ω] [DecidableEq U]
    (P : Ω→ℝ) (hP : ∀ x,0≤P x) (hMass : ∑ x,P x=1)
    (ok : (U↪V)→Ω→Bool) (e δ : ℕ) (hδ : δ≤1)
    (hV : 0<Fintype.card V) (hUV : Fintype.card U≤Fintype.card V)
    (hScale : (Fintype.card U:ℝ)=(e:ℝ)/2+2) (he : 2*(Fintype.card U-1)+δ≤2*e)
    (b η C : ℝ) (hb : 0≤b) (hη : 0≤η) (hη' : η≤1) (hC : 0≤C)
    (hOne : ∀ f, (1-η)*(b^e*(Fintype.card V:ℝ)^(-(e:ℝ)/2))≤weightedTest P (ok f))
    (hTwo : ∀ f g, ¬(exactPositiveOverlapChart f g).1.Nonempty→
      weightedTest P (fun x=>ok f x && ok g x)≤(1+η)*(b^e*(Fintype.card V:ℝ)^(-(e:ℝ)/2))^2)
    (hOverlap : ∀ c : @ExactPositiveOverlapChart U U, ∀ p : ExactPositiveOverlapCell (V:=V) c,
      c.1.Nonempty → weightedTest P (fun x=>ok p.1.1.1 x && ok p.1.1.2 x)≤
        C*(1/Real.sqrt (Fintype.card V))^(2*e-2*(c.1.card-1)-δ)) :
    let n : ℝ := Fintype.card V
    letI : Fintype (@ExactPositiveOverlapChart U U) := Fintype.ofFinite _
    finiteWeightedMean P (fun x=>(literalPositiveCount ok x/n^(2:ℝ)-b^e)^2) ≤
      (b^e)^2*(3*η+2*(Fintype.card U:ℝ)^2/n)+
        (Fintype.card (@ExactPositiveOverlapChart U U):ℝ)*C*n^(-1/2:ℝ) := by
  classical
  letI : Fintype (@ExactPositiveOverlapChart U U) := Fintype.ofFinite _
  let n : ℝ := Fintype.card V
  let N := n^(2:ℝ)
  let m := b^e
  let q := m*n^(-(e:ℝ)/2)
  let B := (Fintype.card (@ExactPositiveOverlapChart U U):ℝ)*C*n^(-1/2:ℝ)
  have hn : 0<n := by dsimp [n]; exact_mod_cast hV
  have hN : 0<N := Real.rpow_pos_of_pos hn _
  have hm : 0≤m := by unfold m; positivity
  have hN5 : N^2=n^4 := by
    dsimp [N]
    rw [←show ((n^(2:ℝ))^((2:ℕ):ℝ))=(n^(2:ℝ))^2 by rw [Real.rpow_natCast],
      ←Real.rpow_mul hn.le]
    have hE : (2:ℝ)*((2:ℕ):ℝ)=((4:ℕ):ℝ) := by norm_num
    rw [hE,Real.rpow_natCast]
  have hBase:= t4BookTemplate_scale n hn (Fintype.card U) e hScale
  have hCardLo : (1-(Fintype.card U:ℝ)^2/n) * n^(Fintype.card U) ≤ (Fintype.card (U↪V):ℝ) := by
    apply (le_div_iff₀ (pow_pos hn _)).mp
    rw [Fintype.card_embedding_eq]
    exact positiveEmbedding_card_lower_rel _ _ hV hUV
  have hCardUp : (Fintype.card (U↪V):ℝ) ≤ n^(Fintype.card U) := by
    rw [Fintype.card_embedding_eq]
    dsimp [n]
    exact_mod_cast Nat.descFactorial_le_pow (Fintype.card V) (Fintype.card U)
  have hMarg : N*(m-m*(η+(Fintype.card U:ℝ)^2/n)) ≤ ∑ f,weightedTest P (ok f) := by
    calc
      _ ≤ ((1-(Fintype.card U:ℝ)^2/n)*n^(Fintype.card U))*((1-η)*q) := by
        have hEq : ((1-(Fintype.card U:ℝ)^2/n)*n^(Fintype.card U))*((1-η)*q) =
            N*m*((1-(Fintype.card U:ℝ)^2/n)*(1-η)) := by
          dsimp [q,N]
          calc
            _ = (n^(Fintype.card U)*n^(-(e:ℝ)/2))*m*((1-(Fintype.card U:ℝ)^2/n)*(1-η)) := by ring
            _ = _ := by rw [hBase]
        rw [hEq]
        have hProd : 0≤((Fintype.card U:ℝ)^2/n)*η := by positivity
        nlinarith only [mul_nonneg (mul_nonneg hN.le hm) hProd]
      _ ≤ (Fintype.card (U↪V):ℝ)*((1-η)*q) := mul_le_mul_of_nonneg_right hCardLo (by
        exact mul_nonneg (sub_nonneg.mpr hη') (mul_nonneg hm (Real.rpow_nonneg hn.le _)))
      _ ≤ _ := by
        simpa [nsmul_eq_mul] using (Finset.sum_le_sum (s:=(Finset.univ : Finset (U↪V))) (fun f _=>hOne f))
  let test (p : (U↪V)×(U↪V)) := weightedTest P (fun x=>ok p.1 x && ok p.2 x)
  let ov (f g : U↪V) := decide (exactPositiveOverlapChart f g).1.Nonempty
  have hTest : ∀ p,0≤test p := by
    intro p
    unfold test weightedTest
    exact Finset.sum_nonneg (fun x _=>by split; exact hP x; exact le_rfl)
  have hOver : (∑ f,∑ g,if ov f g then test (f,g) else 0)≤N^2*B := by
    rw [mul_comm (N^2) B]
    apply (div_le_iff₀ (sq_pos_of_pos hN)).mp
    rw [hN5]
    have hh := t4BookOverlap_normalized_second_term test hTest C hC (2*e) δ hδ (by omega)
      (by push_cast; linarith) he hOverlap
    simpa only [Fintype.sum_prod_type,B,n,ov,decide_eq_true_eq] using hh
  have hMain := literalPositiveCount_normalized_L2_bound P hMass ok ov N m
    (m*(η+(Fintype.card U:ℝ)^2/n)) ((1+η)*q^2) (N^2*B)
    hN hm (by positivity) hMarg (fun f g h=>hTwo f g (of_decide_eq_false h)) hOver
  have hM2 : (Fintype.card (U↪V):ℝ)^2*((1+η)*q^2)≤ (1+η)*m^2*N^2 := by
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hCardUp 2) (by positivity)).trans_eq ?_
    dsimp [q,N]
    calc
      _ = (1+η)*m^2*(n^(Fintype.card U)*n^(-(e:ℝ)/2))^2 := by ring
      _ = _ := by rw [hBase]
  refine hMain.trans ?_
  have hx := div_le_div_of_nonneg_right (add_le_add_right hM2 (N^2*B)) (sq_nonneg N)
  have hEq : ((1+η)*m^2*N^2+N^2*B)/N^2=(1+η)*m^2+B := by
    have hn' : N≠0 := hN.ne'
    field_simp
    ring
  rw [hEq] at hx
  change _≤m^2*(3*η+2*(Fintype.card U:ℝ)^2/n)+B
  calc
    _ ≤ ((1+η)*m^2+B)-m^2+2*m*(m*(η+(Fintype.card U:ℝ)^2/n)) := by linarith only [hx]
    _ = _ := by ring

end JSP960.BookPrivateCavity.SameM
