module

public import Response.SATSign.FaceHighBridge
@[expose] public section

namespace Response.SATSign
open Set Finset

/-- Finite form of the moment-sequence adjacent-product inequality.
Here `x 0` is the first entry of the tail. The final square is actually
a bonus; no convergence of infinite sums is needed at this step. -/
theorem highAdjacent_telescope (x : ℕ→ℝ) (J : ℕ)
    (hx : ∀ j,0≤x j) (hm : ∀ j,x (j+1)≤x j)
    (hd : ∀ j,x j-x (j+1)≤x 0-x 1) :
    x 0*x 1/2+(∑ j∈range J,x (j+1)^2)≤
      ∑ j∈range (J+1),x j*x (j+1) := by
  have tel : ∀ n, (∑ j∈range n,(x j-x (j+1)))=x 0-x n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ,ih]; ring
  have H : (∑ j∈range (J+1),(x j-x (j+1))^2) ≤
      (x 0-x 1)*(x 0-x (J+1)) := by
    rw [← tel (J+1),Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    exact (sq (x j-x (j+1))).symm ▸ mul_le_mul_of_nonneg_right (hd j) (sub_nonneg.2 (hm j))
  have H0 : (x 0-x 1)*(x 0-x (J+1))≤(x 0-x 1)*x 0 :=
    mul_le_mul_of_nonneg_left (sub_le_self _ (hx (J+1))) (sub_nonneg.2 (hm 0))
  have eq : (∑ j∈range (J+1),(x j-x (j+1))^2)=
      x 0^2+2*(∑ j∈range J,x (j+1)^2)+x (J+1)^2-
        2*(∑ j∈range (J+1),x j*x (j+1)) := by
    clear H H0
    induction J with
    | zero => simp; ring
    | succ J ih =>
      simp only [sum_range_succ (n:=J+1),sum_range_succ (f:=fun j=>x (j+1)^2) (n:=J)]
      rw [ih]
      ring
  have h := H.trans H0
  rw [eq] at h
  nlinarith only [h,sq_nonneg (x (J+1))]

variable {ι : Type*}

/-- Finite rectangular version of common-warning (1), using only moment-row
products. The positive excesses pay both cross terms, while pure row
squares use one Cauchy–Schwarz comparison in the same reference row. -/
theorem highCommonWarning_rows (T : Finset ι) (x : ℕ→ι→ℝ) (p q : ℕ→ℝ)
    {H B : ℝ} (hH : 0<H) (J : ℕ)
    (hH0 : (∑ t∈T,x 0 t^2)=H)
    (hx : ∀ j t,0≤x j t) (hm : ∀ j t,x (j+1) t≤x j t)
    (hd : ∀ j t,x (j+1) t-x (j+2) t≤x 1 t-x 2 t)
    (hp : ∀ j,0≤p j) (hq : ∀ j,0≤q j)
    (hcommon : ∀ j t,p j*x 0 t≤x j t)
    (hexcess : ∀ j,q j≤∑ t∈T,(x j t-p j*x 0 t)*x 0 t)
    (hbudget : (∑ t∈T,(x 0 t*x 1 t+(∑ j∈range (J+1),x (j+1) t*x (j+2) t)))≤B) :
    H*p 1+q 1+(p 1*(H*p 2+q 2)+p 2*q 1)/2+
        ∑ j∈range J,(H*p (j+2)+q (j+2))^2/H ≤B := by
  have hdot (j : ℕ) : H*p j+q j≤∑ t∈T,x j t*x 0 t := by
    have h := hexcess j
    simp only [sub_mul,sum_sub_distrib,mul_assoc,← Finset.mul_sum,← pow_two,hH0] at h
    linarith only [h]
  have hcross (j k : ℕ) :
      H*p j*p k+p j*q k+p k*q j≤∑ t∈T,x j t*x k t := by
    have hL := mul_le_mul_of_nonneg_left (hdot k) (hp j)
    have hR := mul_le_mul_of_nonneg_left (hdot j) (hp k)
    rw [Finset.mul_sum] at hL hR
    have hS : ∑ t∈T,(p j*(x k t*x 0 t)+p k*(x j t*x 0 t)-p j*p k*x 0 t^2)≤
        ∑ t∈T,x j t*x k t := by
      apply Finset.sum_le_sum
      intro t _
      have he := mul_nonneg (sub_nonneg.2 (hcommon j t)) (sub_nonneg.2 (hcommon k t))
      nlinarith only [he]
    simp only [sum_sub_distrib,sum_add_distrib,mul_assoc,← Finset.mul_sum,hH0] at hS hL hR
    linarith only [hS,hL,hR]
  have hsquare (j : ℕ) : (H*p j+q j)^2/H≤∑ t∈T,x j t^2 := by
    have C := Finset.sum_mul_sq_le_sq_mul_sq T (fun t=>x j t) (fun t=>x 0 t)
    rw [hH0] at C
    apply (div_le_iff₀ hH).2
    have hP : 0≤H*p j+q j := add_nonneg (mul_nonneg hH.le (hp j)) (hq j)
    exact (pow_le_pow_left₀ hP (hdot j) 2).trans C
  have hpos := sum_le_sum (s:=range J) (fun j _=>hsquare (j+2))
  rw [sum_comm] at hpos
  have hA : ∑ t∈T,(x 1 t*x 2 t/2+∑ j∈range J,x (j+2) t^2) ≤
      ∑ t∈T,(∑ j∈range (J+1),x (j+1) t*x (j+2) t) := by
    apply Finset.sum_le_sum
    intro t _
    exact highAdjacent_telescope (fun j=>x (j+1) t) J (fun j=>hx _ t)
        (fun j=>hm (j+1) t) (fun j=>hd j t)
  simp only [sum_add_distrib,← Finset.sum_div] at hA hbudget
  have hF : H*p 1+q 1≤∑ t∈T,x 0 t*x 1 t := by simpa only [mul_comm] using hdot 1
  have hc : p 1*(H*p 2+q 2)+p 2*q 1≤∑ t∈T,x 1 t*x 2 t := by
    nlinarith only [hcross 1 2]
  linarith only [hpos,hA,hbudget,hF,hc]

end Response.SATSign
