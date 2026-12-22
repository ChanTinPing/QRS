module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
@[expose] public section

/-! Isolated exact calculus for the original North scalar loss.
From the fixed interval-pruning proof keep the true endpoint sign test;
no numerical proposal or floating optimizer is formalized. -/
noncomputable section
namespace Response.SATSign.Middle.NorthFinite
open Set Real

def loss (r m n : ℝ) : ℝ := ((r-1/3)*m+(r-2/3)*n)*(m-n)^2

def lossSlope (r m n : ℝ) : ℝ :=
  (m-n)*(3*(r-1/3)*m-(1-r)*n)/(2*m)

def yLoss (r n y : ℝ) : ℝ := loss r (√(n^2+y)) n

private theorem interval_max_sign {f : ℝ→ℝ} {L U x D : ℝ}
    (hx : x∈Icc L U) (hm : IsMaxOn f (Icc L U) x) (hd : HasDerivAt f D x) :
    (L<x → 0≤D) ∧ (x<U → D≤0) := by
  have hb (y : ℝ) (hy : y∈Icc L U) : (y-x)*D ≤ 0 := by
    have hseg : segment ℝ x (x+(y-x)) ⊆ Icc L U := by
      rw [show x+(y-x)=y by ring]
      exact (convex_Icc _ _).segment_subset hx hy
    have h := hm.isLocalMaxOn.hasFDerivWithinAt_nonpos
      hd.hasFDerivAt.hasFDerivWithinAt (mem_posTangentConeAt_of_segment_subset hseg)
    simpa only [ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul] using h
  have hLU : L≤U := hx.1.trans hx.2
  constructor
  · intro h
    by_contra! hD
    exact (not_lt_of_ge (hb L ⟨le_rfl,hLU⟩)) (mul_pos_of_neg_of_neg (sub_neg.mpr h) hD)
  · intro h
    by_contra! hD
    exact (not_lt_of_ge (hb U ⟨hLU,le_rfl⟩)) (mul_pos (sub_pos.mpr h) hD)

theorem interval_max_tighten {f g : ℝ→ℝ} {L U x ℓ u pLow pHigh p : ℝ}
    (hx : x∈Icc L U) (hm : IsMaxOn f (Icc L U) x)
    (hd : HasDerivAt f (p-g x) x)
    (hg : StrictMonoOn g (Icc L U)) (hℓ : ℓ∈Icc L U) (hu : u∈Icc L U)
    (hp : p∈Icc pLow pHigh) (h₀ : g ℓ≤pLow) (h₁ : pHigh≤g u) :
    x∈Icc ℓ u := by
  obtain ⟨hs₀,hs₁⟩ := interval_max_sign hx hm hd
  constructor
  · apply le_of_not_gt
    intro h
    have ha := hg hx hℓ h
    linarith only [ha,h₀,hp.1,hs₁ (h.trans_le hℓ.2)]
  · apply le_of_not_gt
    intro h
    have ha := hg hu hx h
    linarith only [ha,h₁,hp.2,hs₀ (hu.1.trans_lt h)]

theorem lossSlope_strictOn {r n : ℝ} (hr₀ : 1/2<r) (hr₁ : r≤1) (hn : 0<n) :
    StrictMonoOn (fun m => lossSlope r m n) (Ici n) := by
  intro a ha b hb hab
  have hpa : 0<a := hn.trans_le ha
  have hpb : 0<b := hpa.trans hab
  have hA : 0<(3*(r-1/3))-(1-r) := by linarith only [hr₀]
  have hB : 0≤(1-r)*n := mul_nonneg (sub_nonneg.mpr hr₁) hn.le
  have haC : 0<3*(r-1/3)-((1-r)*n)/a := by
    have hQ : (1-r)*n/a≤1-r := (div_le_iff₀ hpa).mpr
      (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hr₁))
    linarith only [hQ,hA]
  have hK : 3*(r-1/3)-((1-r)*n)/a ≤ 3*(r-1/3)-((1-r)*n)/b :=
    sub_le_sub_left (div_le_div_of_nonneg_left hB hpa hab.le) _
  have he (m : ℝ) (hm : 0<m) : lossSlope r m n =
      (m-n)*(3*(r-1/3)-((1-r)*n)/m)/2 := by
    unfold lossSlope
    field_simp [hm.ne']
  change lossSlope r a n<lossSlope r b n
  rw [he a hpa,he b hpb]
  apply div_lt_div_of_pos_right _ (by norm_num)
  calc
    (a-n)*(3*(r-1/3)-(1-r)*n/a) < (b-n)*(3*(r-1/3)-(1-r)*n/a) :=
      mul_lt_mul_of_pos_right (sub_lt_sub_right hab n) haC
    _ ≤ (b-n)*(3*(r-1/3)-(1-r)*n/b) :=
      mul_le_mul_of_nonneg_left hK (sub_nonneg.mpr hb)




theorem yLoss_derivative {r n y : ℝ} (hp : 0<n^2+y) :
    HasDerivAt (yLoss r n) (lossSlope r (√(n^2+y)) n) y := by
  let m := √(n^2+y)
  have hM : 0<m := sqrt_pos.mpr hp
  have g₀ : HasDerivAt (fun t : ℝ=>n^2+t) 1 y := by
    simpa only [zero_add,Pi.add_def,id_eq] using (hasDerivAt_const y (n^2)).add (hasDerivAt_id y)
  have gm : HasDerivAt (fun t : ℝ=>√(n^2+t)) (1/(2*m)) y := by
    have g := (Real.hasDerivAt_sqrt hp.ne').comp y g₀
    have e : (fun x : ℝ=>√x) ∘ (fun t : ℝ=>n^2+t) = (fun t : ℝ=>√(n^2+t)) := rfl
    rw [e] at g
    simpa only [m,one_div,mul_one] using g
  have hC : HasDerivAt (fun t : ℝ=>(r-2/3)*n+(r-1/3)*√(n^2+t)) ((r-1/3)*(1/(2*m))) y := by
    simpa only [zero_add,Pi.add_def] using (hasDerivAt_const y ((r-2/3)*n)).add (gm.const_mul (r-1/3))
  have hQ := ((gm.sub_const n).pow 2)
  have ht := hC.mul hQ
  have he : ((r-1/3)*(1/(2*m)))*(m-n)^2+
      ((r-2/3)*n+(r-1/3)*m)*((2:ℝ)*(m-n)^1*(1/(2*m))) = lossSlope r m n := by
    unfold lossSlope
    field_simp [hM.ne']
    ring
  rw [← he]
  convert ht using 1
  · ext t
    unfold yLoss loss
    simp only [Pi.mul_apply,Pi.pow_apply]
    ring

theorem yLoss_slope_strictOn {r n : ℝ} (hr₀ : 1/2<r) (hr₁ : r≤1) (hn : 0<n) :
    StrictMonoOn (fun y : ℝ=>lossSlope r (√(n^2+y)) n) (Ici 0) := by
  intro a ha b hb hab
  have hs (x : ℝ) (hx : 0≤x) : n≤√(n^2+x) := by
    apply (le_sqrt hn.le (by positivity)).mpr
    linarith only [hx]
  exact lossSlope_strictOn hr₀ hr₁ hn (hs a ha) (hs b hb)
    (sqrt_lt_sqrt (add_nonneg (sq_nonneg _) (show 0≤a from ha)) (by linarith only [hab]))

/-- Old endpoint need not be re-certified when the pruning changes only
one of the two endpoints, as in the original exact interval checker. -/
theorem prune_endpoints {f g : ℝ→ℝ} {L U x ℓ u pLo pHi p : ℝ}
    (hx : x∈Icc L U) (hm : IsMaxOn f (Icc L U) x)
    (hd : HasDerivAt f (p-g x) x) (hg : StrictMonoOn g (Icc L U))
    (hℓ : ℓ∈Icc L U) (hu : u∈Icc L U)
    (hp : p∈Icc pLo pHi) (hcL : ℓ=L ∨ g ℓ≤pLo) (hcU : u=U ∨ pHi≤g u) :
    x∈Icc ℓ u := by
  obtain ⟨hs₀,hs₁⟩ := interval_max_sign hx hm hd
  constructor
  · rcases hcL with he|hL
    · rw [he]; exact hx.1
    · apply le_of_not_gt
      intro h
      have ha := hg hx hℓ h
      linarith only [ha,hL,hp.1,hs₁ (h.trans_le hℓ.2)]
  · rcases hcU with he|hU
    · rw [he]; exact hx.2
    · apply le_of_not_gt
      intro h
      have ha := hg hu hx h
      linarith only [ha,hU,hp.2,hs₀ (hu.1.trans_lt h)]

theorem yLoss_exact_taylor {r n m M : ℝ} (hM : 0<M) :
    loss r m n - loss r M n - lossSlope r M n*(m^2-M^2) =
      (m-M)^2*((r-1/3)*(m+M/2)-(1-r)*n^2/(2*M)) := by
  unfold loss lossSlope
  field_simp [hM.ne']
  ring

private theorem curvature_of_between {r n M a b m D : ℝ}
    (hm₀ : a≤m) (hm₁ : m≤b) (hD : 0≤D)
    (ha : D*(a+M)^2≤(r-1/3)*(a+M/2)-(1-r)*n^2/(2*M))
    (hb : D*(b+M)^2≤(r-1/3)*(b+M/2)-(1-r)*n^2/(2*M)) :
    D*(m+M)^2≤(r-1/3)*(m+M/2)-(1-r)*n^2/(2*M) := by
  by_cases h : a=b
  · have he : m=a := le_antisymm (hm₁.trans_eq h.symm) hm₀
    simpa only [he] using ha
  have hlt : a<b := lt_of_le_of_ne (hm₀.trans hm₁) h
  let u := (b-m)/(b-a)
  let v := (m-a)/(b-a)
  have hu : 0≤u := div_nonneg (sub_nonneg.mpr hm₁) (sub_nonneg.mpr hlt.le)
  have hv : 0≤v := div_nonneg (sub_nonneg.mpr hm₀) (sub_nonneg.mpr hlt.le)
  have huv : u+v=1 := by unfold u v; field_simp [sub_ne_zero.mpr (ne_of_gt hlt)]; ring
  have hm : m=u*a+v*b := by unfold u v; field_simp [sub_ne_zero.mpr (ne_of_gt hlt)]; ring
  have hq : (m+M)^2 ≤ u*(a+M)^2+v*(b+M)^2 := by
    have h₀ := mul_nonneg (mul_nonneg hu hv) (sq_nonneg (a-b))
    have he : u*(a+M)^2+v*(b+M)^2-(m+M)^2=u*v*(a-b)^2 := by
      calc
        _ = u*(a+M)^2+v*(b+M)^2-(u*(a+M)+v*(b+M))^2 := by
          rw [show m+M=u*(a+M)+v*(b+M) by rw [hm]; linear_combination -M*huv]
        _ = _ := by linear_combination (-u*(a+M)^2-v*(b+M)^2)*huv
    linarith only [he,h₀]
  have B : u*((r-1/3)*(a+M/2)-(1-r)*n^2/(2*M))+
      v*((r-1/3)*(b+M/2)-(1-r)*n^2/(2*M)) =
      (r-1/3)*(m+M/2)-(1-r)*n^2/(2*M) := by
    rw [hm]
    linear_combination ((r-1/3)*M/2-(1-r)*n^2/(2*M))*huv
  linarith only [mul_le_mul_of_nonneg_left hq hD,
    mul_le_mul_of_nonneg_left ha hu,mul_le_mul_of_nonneg_left hb hv,B]

theorem yLoss_endpoint_remainder {r n y c a b D : ℝ}
    (hc : 0<n^2+c) (hy : 0≤n^2+y) (hD : 0≤D)
    (hm₀ : a≤√(n^2+y)) (hm₁ : √(n^2+y)≤b)
    (ha : D*(a+√(n^2+c))^2≤(r-1/3)*(a+√(n^2+c)/2)-(1-r)*n^2/(2*√(n^2+c)))
    (hb : D*(b+√(n^2+c))^2≤(r-1/3)*(b+√(n^2+c)/2)-(1-r)*n^2/(2*√(n^2+c))) :
    yLoss r n c + lossSlope r (√(n^2+c)) n*(y-c) + D*(y-c)^2≤yLoss r n y := by
  let m := √(n^2+y)
  let M := √(n^2+c)
  have hM : 0<M := sqrt_pos.mpr hc
  have h := curvature_of_between hm₀ hm₁ hD ha hb
  have h' := mul_le_mul_of_nonneg_left h (sq_nonneg (m-M))
  have he := yLoss_exact_taylor (r:=r) (n:=n) (m:=m) hM
  have hdiff : (m-M)*(m+M)=y-c := by
    calc
      _ = m^2-M^2 := by ring
      _ = _ := by dsimp [m,M]; rw [sq_sqrt hy,sq_sqrt hc.le]; ring
  rw [show (m-M)^2*(D*(m+M)^2)=D*(y-c)^2 by
    calc
      _ = D*((m-M)*(m+M))^2 := by ring
      _ = _ := by rw [hdiff]] at h'
  rw [show m^2-M^2=y-c by nlinarith only [hdiff]] at he
  change loss r M n + lossSlope r M n*(y-c) + D*(y-c)^2≤loss r m n
  linarith only [he,h']

#print axioms prune_endpoints
#print axioms yLoss_derivative
#print axioms yLoss_endpoint_remainder
end Response.SATSign.Middle.NorthFinite
