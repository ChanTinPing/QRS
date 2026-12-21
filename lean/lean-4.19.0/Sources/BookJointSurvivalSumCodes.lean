module

public import BookJointSurvivalRealRankUpper
@[expose] public section

/-! Sum the exact code spaces without exposing their marks again.
Every ordinary birth contributes an exponential-series term; the
cutoff enters only the number of endpoint references, not the clock
loss per chain. -/

namespace JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.CodegreeMomentAssembly
open JSP960.BookSingleSurvival.WitnessMass JSP960.BookPrivateCavity
open scoped BigOperators

noncomputable def codeWidth (r a D : ℕ) : ℝ :=
  (2*(r+2*((2*a+15)*(r+1))*D+(r+1)+1) : ℕ)

noncomputable def jointTime (d eta : ℝ) : ℝ := (1+eta)^2*timeBudget d

noncomputable def normalExtraFactor (n r a D : ℕ) (p d eta : ℝ) : ℝ :=
  (27:ℝ)^(2*a+12)*(codeWidth r a D)^(2*(2*a+12)+2) * (1+2*d)^(8*a+48) *
    Real.exp ((27:ℝ)^3*n*p^2*((4*a+24):ℕ)*jointTime d eta)

noncomputable def capExtraFactor (n r a D : ℕ) (p d eta : ℝ) : ℝ :=
  (27:ℝ)^(2*a+15)*(codeWidth r a D)^(2*(2*a+15)+3) * (1+2*d)^(4*(2*a+15)) *
    Real.exp ((27:ℝ)^3*n*p^2*(2*(2*a+15):ℕ)*jointTime d eta)

private theorem finite_exponential_series (K : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (∑ b : Fin K,x^b.val/(b.val.factorial:ℝ)) ≤ Real.exp x := by
  rw [Fin.sum_univ_eq_sum_range (fun b : ℕ => x^b/(b.factorial:ℝ)),
    Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]
  exact (NormedSpace.expSeries_div_summable x).sum_le_tsum _
    (fun _ _ => by positivity)

private theorem sum_card_weighted {K : ℕ} (J : Fin K → Type*) [∀ k,Fintype (J k)]
    {V X : ℝ} (hV : 0 ≤ V) (hX : 0 ≤ X)
    (w : (Σ b : Fin K,J b) → ℝ)
    (h : ∀ b : Fin K, (∑ y : J b,w ⟨b,y⟩) ≤ V*X^b.val/(b.val.factorial:ℝ)) :
    (∑ c : Σ b : Fin K,J b,w c) ≤ V*Real.exp X := by
  rw [Fintype.sum_sigma]
  calc
    _ ≤ ∑ b : Fin K,V*(X^b.val/(b.val.factorial:ℝ)) :=
      Finset.sum_le_sum (fun b _ => by simpa only [mul_div_assoc] using h b)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (finite_exponential_series K hX) hV

private theorem normal_reference_width {r a D : ℕ}
    (j : Fin r) (b : Fin ((4*a+24)*(j.val+1)*D+1)) :
    (2*(r+b.val+(j.val+1)+1) : ℕ) ≤ codeWidth r a D := by
  unfold codeWidth
  have hf : b.val ≤ (4*a+24)*(j.val+1)*D := by have := b.isLt; omega
  have hg : (4*a+24)*(j.val+1)*D ≤ 2*((2*a+15)*(r+1))*D := by
    apply Nat.mul_le_mul_right
    rw [show 2*((2*a+15)*(r+1)) = (2*(2*a+15))*(r+1) by ring]
    exact Nat.mul_le_mul (by omega) (by have := j.isLt; omega)
  exact_mod_cast (show 2*(r+b.val+(j.val+1)+1) ≤ 2*(r+2*((2*a+15)*(r+1))*D+(r+1)+1) from by
    have := j.isLt
    omega)

private theorem cap_reference_width {r a D : ℕ}
    (b : Fin (2*((2*a+15)*(r+1))*D+1)) :
    (2*(r+b.val+(r+1)+1) : ℕ) ≤ codeWidth r a D := by
  unfold codeWidth
  exact_mod_cast (show 2*(r+b.val+(r+1)+1) ≤ 2*(r+2*((2*a+15)*(r+1))*D+(r+1)+1) from by
    have := b.isLt
    omega)

private theorem nat_normal_entropy_to_real (card n b k c w : ℕ)
    (h : card ≤ (27^3*n)^b*(27^c*w^(2*c+2))^k) :
    (card:ℝ) ≤ ((27:ℝ)^3*n)^b*((27:ℝ)^c*(w:ℝ)^(2*c+2))^k := by exact_mod_cast h

private theorem nat_capped_entropy_to_real (card n b k c w : ℕ)
    (h : card ≤ n*(27^3*n)^b*(27^c*w^(2*c+3))^k) :
    (card:ℝ) ≤ n*((27:ℝ)^3*n)^b*((27:ℝ)^c*(w:ℝ)^(2*c+3))^k := by exact_mod_cast h

private theorem width_power_comparison {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (c k s : ℕ) :
    ((27:ℝ)^c*x^s)^k ≤ ((27:ℝ)^c*y^s)^k := by
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy s) (by positivity)) k

private theorem normal_branch_algebra (C p f W h A Q I : ℝ) (s k b c : ℕ) :
    (f^b*W^k)*(C*p^(s+2*b)*Q*h^(c*k)*A^b/I) =
      (C*p^s*(W*h^c)^k*Q)*(f*p^2*A)^b/I := by
  rw [pow_add p s, pow_mul p 2 b, pow_mul h c k,
    mul_pow W (h^c) k,mul_pow (f*p^2) A b,mul_pow f (p^2) b]
  ring

private theorem cap_branch_algebra (C p f n W h A I : ℝ) (s k b c : ℕ) :
    (n*f^b*W^k)*(C*p^(s+2*(b+1))*h^(c*k)*A^b/I) =
      (n*p^2*C*p^s*(W*h^c)^k)*(f*p^2*A)^b/I := by
  rw [pow_add p s, pow_mul p 2 (b+1),pow_succ (p^2) b,pow_mul h c k,
    mul_pow W (h^c) k,mul_pow (f*p^2) A b,mul_pow f (p^2) b]
  ring

set_option maxHeartbeats 350000 in
theorem normal_code_sum_upper (n r a D : ℕ) {C p d eta : ℝ}
    (hC : 0 ≤ C) (hp : 0 ≤ p) (hd : 0 < d) (he : 0 ≤ eta) :
    (∑ z : NormalID n r a D, (C*p^normalSize z)*normalPrice d eta z) ≤
      ∑ j : Fin r, C*p^(r+(j.val+1))*
        (normalExtraFactor n r a D p d eta)^(j.val+1)*
        (((1+eta)*benchmark d 1)^(r-(2*a+12)*(j.val+1))) := by
  classical
  have hQ := (benchmark_pos hd.le (by norm_num : (0:ℝ) ≤ 1)).le
  have hA : 0 ≤ jointTime d eta := by unfold jointTime; exact mul_nonneg (sq_nonneg _) (timeBudget_nonneg hd)
  have hW : 0 ≤ codeWidth r a D := by unfold codeWidth; positivity
  rw [Fintype.sum_sigma]
  refine Finset.sum_le_sum fun j _ => ?_
  let k := j.val+1
  let bMax := (4*a+24)*k*D+1
  let W := (27:ℝ)^(2*a+12)*(codeWidth r a D)^(2*(2*a+12)+2)
  let τ := ((27:ℝ)^3*n*p^2)*((4*a+24)*k:ℕ)*jointTime d eta
  let V := C * p^(r+k) * (W*(1+2*d)^(8*a+48))^k * ((1+eta)*benchmark d 1)^(r-(2*a+12)*k)
  have hτ : 0 ≤ τ := by unfold τ; positivity
  have hV : 0 ≤ V := by unfold V W; positivity
  have hh := sum_card_weighted (fun b : Fin bMax => NumericShapeCode n r b.val k (2*a+12))
    hV hτ (fun z => (C*p^normalSize ⟨j,z⟩)*normalPrice d eta ⟨j,z⟩) ?_
  · refine hh.trans_eq ?_
    unfold τ V W normalExtraFactor
    have hk : (Real.exp ((27:ℝ)^3*n*p^2*((4*a+24):ℕ)*jointTime d eta))^k =
        Real.exp ((27:ℝ)^3*n*p^2*↑((4*a+24)*k)*jointTime d eta) := by
      rw [← Real.exp_natCast_mul]
      congr 1
      push_cast
      ring
    change _ = C*p^(r+k)*(_*_*Real.exp _)^k*_
    rw [mul_pow _ (Real.exp _),hk]
    ring
  · intro b
    let w : ℕ := 2*(r+b.val+k+1)
    let f : ℝ := (27:ℝ)^3*(n:ℝ)
    have hf : 0 ≤ f := by dsimp [f]; positivity
    have hw : (w:ℝ) ≤ codeWidth r a D := normal_reference_width (a:=a) (D:=D) j b
    have hwr : ((27:ℝ)^(2*a+12)*(w:ℝ)^(2*(2*a+12)+2))^k ≤ W^k :=
      width_power_comparison (Nat.cast_nonneg w) hw (2*a+12) k (2*(2*a+12)+2)
    have hCount : (Fintype.card (NumericShapeCode n r b.val k (2*a+12)) : ℝ) ≤ f^b.val*W^k := by
      calc
        _ ≤ f^b.val*((27:ℝ)^(2*a+12)*(w:ℝ)^(2*(2*a+12)+2))^k :=
          nat_normal_entropy_to_real _ n b.val k (2*a+12) w
            (numeric_entropy_polynomial_le n r b.val k (2*a+12))
        _ ≤ _ := mul_le_mul_of_nonneg_left hwr (pow_nonneg hf b.val)
    let q := (1+eta)*benchmark d 1
    let U := C*p^(r+k+2*b.val)*q^(r-(2*a+12)*k) * (1+2*d)^((8*a+48)*k) *
        (↑((4*a+24)*k)*jointTime d eta)^b.val/(b.val.factorial:ℝ)
    have hU : 0 ≤ U := by unfold U q; positivity
    calc
      _ = (Fintype.card (NumericShapeCode n r b.val k (2*a+12)) : ℝ)*U := by
        have hWeight (z : NumericShapeCode n r b.val k (2*a+12)) :
            (C*p^normalSize (n:=n) (r:=r) (a:=a) (D:=D) ⟨j,⟨b,z⟩⟩) *
              normalPrice (n:=n) (r:=r) (a:=a) (D:=D) d eta ⟨j,⟨b,z⟩⟩ = U := by
          dsimp only [normalSize,normalPrice,k,q,U,jointTime]
          ring
        calc
          _ = ∑ _ : NumericShapeCode n r b.val k (2*a+12), U :=
            Finset.sum_congr rfl (fun z _ => hWeight z)
          _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      _ ≤ _ * U := mul_le_mul_of_nonneg_right hCount hU
      _ = _ := by
        have hhτ : τ = f*p^2*(↑((4*a+24)*k)*jointTime d eta) := by unfold τ f; ring
        rw [hhτ]
        exact normal_branch_algebra C p f W (1+2*d) (↑((4*a+24)*k)*jointTime d eta)
          (q^(r-(2*a+12)*k)) (b.val.factorial:ℝ) (r+k) k b.val (8*a+48)

set_option maxHeartbeats 1100000 in
theorem capped_code_sum_upper (n r a D : ℕ) {C p d eta : ℝ}
    (hC : 0 ≤ C) (hp : 0 ≤ p) (hd : 0 < d) :
    (∑ z : CappedID n r a D (r+1), (C*p^cappedSize z)*cappedPrice d eta z) ≤
      (r+1:ℝ) * (n*p^2) * C*p^(r+(r+1)) * (capExtraFactor n r a D p d eta)^(r+1) := by
  classical
  have hA : 0 ≤ jointTime d eta := by unfold jointTime; exact mul_nonneg (sq_nonneg _) (timeBudget_nonneg hd)
  have hW : 0 ≤ codeWidth r a D := by unfold codeWidth; positivity
  let q := r+1
  let c := 2*a+15
  let bMax := 2*(c*q)*D+1
  let W := (27:ℝ)^c*(codeWidth r a D)^(2*c+3)
  let τ := (27:ℝ)^3*n*p^2*↑(2*(c*q))*jointTime d eta
  let V := n*p^2*C*p^(r+q)*(W*(1+2*d)^(4*c))^q
  have hτ : 0 ≤ τ := by unfold τ; positivity
  have hV : 0 ≤ V := by unfold V W; positivity
  rw [Fintype.sum_sigma]
  have hTerm (j : Fin q) :
      (∑ z : Σ b : Fin bMax,CappedShapeCode n r b.val j.val (q-j.val) (c*q),
      (C*p^cappedSize ⟨j,z⟩)*cappedPrice d eta ⟨j,z⟩) ≤ V*Real.exp τ := by
    apply sum_card_weighted _ hV hτ
    intro b
    have hK : j.val+(q-j.val)=q := Nat.add_sub_of_le j.isLt.le
    let w : ℕ := 2*(r+b.val+q+1)
    let f : ℝ := (27:ℝ)^3*(n:ℝ)
    have hf : 0 ≤ f := by dsimp [f]; positivity
    have hw : (w:ℝ) ≤ codeWidth r a D := cap_reference_width (r:=r) (a:=a) (D:=D) b
    have hwr : ((27:ℝ)^c*(w:ℝ)^(2*c+3))^q ≤ W^q :=
      width_power_comparison (Nat.cast_nonneg w) hw c q (2*c+3)
    have hF : 0 ≤ (n:ℝ)*f^b.val := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hf _)
    have hCount : (Fintype.card (CappedShapeCode n r b.val j.val (q-j.val) (c*q)):ℝ) ≤
        n*f^b.val*W^q := by
      calc
        _ ≤ n*f^b.val*((27:ℝ)^c*(w:ℝ)^(2*c+3))^q :=
          nat_capped_entropy_to_real _ n b.val q c w
            (capped_entropy_polynomial_le n r b.val j.val (q-j.val) c q (Nat.succ_le_succ (Nat.zero_le _)) hK)
        _ ≤ _ := mul_le_mul_of_nonneg_left hwr hF
    let U := C*p^(r+q+2*(b.val+1))*(1+2*d)^(4*(c*q)) *
      (↑(2*(c*q))*jointTime d eta)^b.val/(b.val.factorial:ℝ)
    have hU : 0 ≤ U := by unfold U; positivity
    calc
      _ = (Fintype.card (CappedShapeCode n r b.val j.val (q-j.val) (c*q)) : ℝ)*U := by
        have hWeight (z : CappedShapeCode n r b.val j.val (q-j.val) (c*q)) :
            (C*p^cappedSize (n:=n) (r:=r) (a:=a) (D:=D) (q:=q) ⟨j,⟨b,z⟩⟩) *
              cappedPrice (n:=n) (r:=r) (a:=a) (D:=D) (q:=q) d eta ⟨j,⟨b,z⟩⟩ = U := by
          dsimp only [cappedSize,cappedPrice,c,q,U,jointTime]
          ring
        calc
          _ = ∑ _ : CappedShapeCode n r b.val j.val (q-j.val) (c*q), U :=
            Finset.sum_congr rfl (fun z _ => hWeight z)
          _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      _ ≤ _ * U := mul_le_mul_of_nonneg_right hCount hU
      _ = _ := by
        have hhτ : τ = f*p^2*(↑(2*(c*q))*jointTime d eta) := by unfold τ f; ring
        dsimp only [U,V]
        rw [hhτ,show 4*(c*q)=(4*c)*q by ring]
        exact cap_branch_algebra C p f n W (1+2*d) (↑(2*(c*q))*jointTime d eta)
          (b.val.factorial:ℝ) (r+q) q b.val (4*c)
  calc
    _ ≤ ∑ _j : Fin q,V*Real.exp τ := Finset.sum_le_sum (fun j _ => hTerm j)
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      unfold V τ W capExtraFactor
      have hk : (Real.exp ((27:ℝ)^3*n*p^2*(2*(2*a+15):ℕ)*jointTime d eta))^q =
          Real.exp ((27:ℝ)^3*n*p^2*↑(2*(c*q))*jointTime d eta) := by
        rw [← Real.exp_natCast_mul]
        congr 1
        unfold c
        push_cast
        ring
      rw [mul_pow _ (Real.exp _),hk]
      unfold q c
      push_cast
      ring

end JSP960.BookJointSurvival.Timeline

