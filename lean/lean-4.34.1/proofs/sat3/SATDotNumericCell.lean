module

public import SATDotNumericCorner
public import SATDotMixedCells
@[expose] public section

/-! Real meaning of an integer-cell certificate.  The very same chart
handles the seven signed mixed rows and the positive-mass pure rows. -/
noncomputable section
namespace Response.SATSign.DotMoment.NumericAxis
open Response.ER (UnitInterval)
open Response.SAT
open Finset

structure Atom where
  old : ℤ
  post : ℤ
  weight : ℤ
deriving Inhabited

def coordQ (a : ℤ) : ℝ := (a:ℝ)/10^14
def coeffU (a : ℤ) : ℝ := (a:ℝ)/10^12
def slopeB (a : ℤ) : ℝ := (a:ℝ)/10^10
def errorE (a : ℤ) : ℝ := (a:ℝ)/10^9

def oldPart (A : Atom) (x : ℝ) : ℝ := coeffU A.weight / √(1-x*coordQ A.old)
def postPart (A : Atom) (p : ℝ) : ℝ := (1-√(1-p*coordQ A.post))^2/2

theorem massAt_chord {A m p p₀ p₁ c d : ℝ}
    (hc : 0≤c) (hd : 0≤d) (hcd : c+d=1)
    (h₀ : 0≤p₀) (h₁ : 0≤p₁) (hP : p=c*p₀+d*p₁) :
    A*p^2≤c*massAt A m p₀+d*massAt A m p₁ := by
  unfold massAt
  by_cases hA : 0≤A
  · simp only [hA, ite_true]
    have h := mul_le_mul_of_nonneg_left (pow_upper_chord h₀ h₁ hc hd hcd hP 2) hA
    linarith only [h]
  · simp only [hA, ite_false]
    have s := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hA) (sq_nonneg (p-m))
    have he : c*(A*m*(2*p₀-m))+d*(A*m*(2*p₁-m))=A*m*(2*p-m) := by
      rw [hP]
      linear_combination (-A*m^2)*hcd
    rw [he]
    nlinarith only [s]

theorem numerically_checked_cell {ι J : Type} [Fintype ι] [Fintype J]
    (P : ι → Atom) (kv : J → ℕ×ℤ)
    {C S : ℤ} {s t : ℕ} {a b e x₀ x₁ p₀ p₁ d₀ d₁ ℓ : ℤ}
    {X Y : ι → Axis} {u : Input}
    (hC : 0<C) (hS : 0<S) (hb : 0≤b)
    (hx₀ : 0≤x₀) (hx : x₀<x₁) (hx₁ : x₁≤C)
    (hp₀ : 0≤p₀) (hp : p₀<p₁) (hp₁ : p₁≤C)
    (hux : coord C x₀≤u.1.val ∧ u.1.val≤coord C x₁)
    (hup : coord C p₀≤u.2.val ∧ u.2.val≤coord C p₁)
    (hA : ∀ i, 0≤(P i).old ∧ (P i).old<Q ∧ 0≤(P i).post ∧ (P i).post≤Q ∧ 0≤(P i).weight)
    (hX : ∀ i,leftOK C x₀ x₁ (P i).old (P i).weight (X i))
    (hY : ∀ i,rightOK C p₀ p₁ (P i).post (Y i))
    (hD₀ : d₀*S≤∑ j,polyLower S C x₀ (x₀+x₁) (kv j).1 (kv j).2)
    (hD₁ : d₁*S≤∑ j,polyLower S C x₁ (x₀+x₁) (kv j).1 (kv j).2)
    (h00 : cornerOK C s t a b e (p₀+p₁) x₀ p₀ d₀ ℓ (∑ i,(X i).lo*(Y i).lo))
    (h01 : cornerOK C s t a b e (p₀+p₁) x₀ p₁ d₀ ℓ (∑ i,(X i).lo*(Y i).hi))
    (h10 : cornerOK C s t a b e (p₀+p₁) x₁ p₀ d₁ ℓ (∑ i,(X i).hi*(Y i).lo))
    (h11 : cornerOK C s t a b e (p₀+p₁) x₁ p₁ d₁ ℓ (∑ i,(X i).hi*(Y i).hi)) :
    u.2.val^s*u.1.val^t+slopeB a*u.2.val^2-2*slopeB b*(∑ i,oldPart (P i) u.1.val*postPart (P i) u.2.val)
      ≤ (∑ j,((kv j).2:ℝ)/10^12*u.1.val^(kv j).1) + (u.2.val-u.1.val)*coeffU ℓ + errorE e := by
  have hcr : 0<(C:ℝ) := by exact_mod_cast hC
  have hxc : coord C x₀<coord C x₁ :=
    div_lt_div_of_pos_right (by exact_mod_cast hx) hcr
  have hpc : coord C p₀<coord C p₁ :=
    div_lt_div_of_pos_right (by exact_mod_cast hp) hcr
  obtain ⟨i,j,hi,hj,hij,hux'⟩ := convex_weights hux.1 hux.2 hxc
  obtain ⟨k,l,hk,hl,hkl,hup'⟩ := convex_weights hup.1 hup.2 hpc
  have x₀' : 0≤coord C x₀ := div_nonneg (by exact_mod_cast hx₀) hcr.le
  have x₁' : 0≤coord C x₁ := x₀'.trans hxc.le
  have p₀' : 0≤coord C p₀ := div_nonneg (by exact_mod_cast hp₀) hcr.le
  have p₁' : 0≤coord C p₁ := p₀'.trans hpc.le
  have xm₀ : 0≤mid C x₀ x₁ := by
    apply div_nonneg _ (by positivity)
    exact add_nonneg (by exact_mod_cast hx₀) (by exact_mod_cast hx₀.trans hx.le)
  have xm₁ : mid C x₀ x₁≤1 := by
    apply (div_le_one (by positivity)).2
    have h₀ : (x₀:ℝ)≤(C:ℝ) := by exact_mod_cast hx.le.trans hx₁
    have h₁ : (x₁:ℝ)≤(C:ℝ) := by exact_mod_cast hx₁
    linarith only [h₀,h₁]
  have pm₁ : mid C p₀ p₁<1 := by
    apply (div_lt_one (by positivity)).2
    have h₀ : (p₀:ℝ)<(C:ℝ) := by exact_mod_cast hp.trans_le hp₁
    have h₁ : (p₁:ℝ)≤(C:ℝ) := by exact_mod_cast hp₁
    linarith only [h₀,h₁]
  have LD := (add_le_add (mul_le_mul_of_nonneg_left (polyEntry kv hC hS hD₀) hi)
    (mul_le_mul_of_nonneg_left (polyEntry kv hC hS hD₁) hj)).trans
      (polyAxis_convex kv hi hj hij xm₀ x₀' x₁' hux')
  have LG (n : ι) :
      0≤ i*factor (X n).lo+j*factor (X n).hi ∧
          i*factor (X n).lo+j*factor (X n).hi≤oldPart (P n) u.1.val := by
    obtain ⟨h₀,h₁,_,_,h₄⟩ := hA n
    have h0' : 0≤coordQ (P n).old := div_nonneg (by exact_mod_cast h₀) (by norm_num)
    have h1' : coordQ (P n).old<1 := by
      apply (div_lt_one (by norm_num)).2
      exact_mod_cast h₁
    have hm : 0<1-coordQ (P n).old*mid C x₀ x₁ :=
      sub_pos.mpr ((mul_le_of_le_one_right h0' xm₁).trans_lt h1')
    have hU : 0<1-coordQ (P n).old*u.1.val :=
      sub_pos.mpr ((mul_le_of_le_one_right h0' u.1.property.2).trans_lt h1')
    have hW : 0≤coeffU (P n).weight := div_nonneg (by exact_mod_cast h₄) (by norm_num)
    have hp' := leftEndpoints hC hx h₀ h₄ (hX n)
    have hh : factor (X n).lo=0 ∧ factor (X n).hi=0 ∨
        factor (X n).lo≤leftLine (coordQ (P n).old) (coeffU (P n).weight) (mid C x₀ x₁) (coord C x₀) ∧
        factor (X n).hi≤leftLine (coordQ (P n).old) (coeffU (P n).weight) (mid C x₀ x₁) (coord C x₁) := by
      rcases hp' with ⟨h₀,h₁⟩ | h
      · exact Or.inl ⟨by simp [factor,h₀],by simp [factor,h₁]⟩
      · exact Or.inr h
    exact actualOldAxis hi hj hij hux' hm hU hW (by unfold factor; positivity)
      (by unfold factor; positivity) hh
  have LH (n : ι) :
      0≤ k*factor (Y n).lo+l*factor (Y n).hi ∧
          k*factor (Y n).lo+l*factor (Y n).hi≤postPart (P n) u.2.val := by
    obtain ⟨_,_,h₀,h₁,_⟩ := hA n
    have h0' : 0≤coordQ (P n).post := div_nonneg (by exact_mod_cast h₀) (by norm_num)
    have h1' : coordQ (P n).post≤1 := by
      apply (div_le_one (by norm_num)).2
      exact_mod_cast h₁
    have pm₀ : 0≤mid C p₀ p₁ := by
      apply div_nonneg _ (by positivity)
      exact add_nonneg (by exact_mod_cast hp₀) (by exact_mod_cast hp₀.trans hp.le)
    have hm : 0<1-coordQ (P n).post*mid C p₀ p₁ :=
      sub_pos.mpr ((mul_le_of_le_one_left pm₀ h1').trans_lt pm₁)
    have hU : 0≤1-coordQ (P n).post*u.2.val :=
      sub_nonneg.mpr ((mul_le_of_le_one_left u.2.property.1 h1').trans u.2.property.2)
    have hp' := rightEndpoints hC hp h₀ (hY n)
    have hh : factor (Y n).lo=0 ∧ factor (Y n).hi=0 ∨
        factor (Y n).lo≤rightLine (coordQ (P n).post) (mid C p₀ p₁) (coord C p₀) ∧
        factor (Y n).hi≤rightLine (coordQ (P n).post) (mid C p₀ p₁) (coord C p₁) := by
      rcases hp' with ⟨h₀,h₁⟩ | h
      · exact Or.inl ⟨by simp [factor,h₀],by simp [factor,h₁]⟩
      · exact Or.inr h
    exact actualPostAxis hk hl hkl hup' hm hU (by unfold factor; positivity)
      (by unfold factor; positivity) hh
  let A (x p : ℤ) := (coord C p)^s*(coord C x)^t+massAt (slopeB a) (mid C p₀ p₁) (coord C p)
  have hF : u.2.val^s*u.1.val^t+slopeB a*u.2.val^2 ≤
      k*(i*A x₀ p₀+j*A x₁ p₀)+l*(i*A x₀ p₁+j*A x₁ p₁) := by
    have ht := mul_le_mul (pow_upper_chord p₀' p₁' hk hl hkl hup' s)
      (pow_upper_chord x₀' x₁' hi hj hij hux' t) (pow_nonneg u.1.property.1 _)
      (by positivity)
    have ha := massAt_chord (A:=slopeB a) (m:=mid C p₀ p₁) hk hl hkl p₀' p₁' hup'
    have he : k*(i*A x₀ p₀+j*A x₁ p₀)+l*(i*A x₀ p₁+j*A x₁ p₁)=
        (k*(coord C p₀)^s+l*(coord C p₁)^s)*(i*(coord C x₀)^t+j*(coord C x₁)^t)+
        (i+j)*(k*massAt (slopeB a) (mid C p₀ p₁) (coord C p₀)+
          l*massAt (slopeB a) (mid C p₀ p₁) (coord C p₁)) := by unfold A; ring
    rw [he,hij,one_mul]
    exact add_le_add ht ha
  have hd (f g : ι → ℕ) : ((∑ i,(f i:ℤ)*(g i:ℤ):ℤ):ℝ)/10^24 =
      ∑ i,factor (f i)*factor (g i) := by
    push_cast
    rw [sum_div]
    apply sum_congr rfl
    intro n _
    unfold factor
    ring
  have hh (x p d : ℤ) (f g : ι→ℕ)
      (h : cornerOK C s t a b e (p₀+p₁) x p d ℓ (∑ i,(f i:ℤ)*(g i:ℤ))) :
      A x p-2*slopeB b*(∑ i,factor (f i)*factor (g i)) ≤
        coeffU d+coeffU ℓ*(coord C p-coord C x)+errorE e := by
    have ht := corner_sound hC h
    rw [hd] at ht
    simpa only [A,slopeB,mid,coeffU,errorE,Int.cast_add] using ht
  have hb' : 0≤2*slopeB b := by unfold slopeB; positivity
  have h := mixed_dual_cell hi hj hk hl hij hkl hb' hux' hup' hF LD LG LH
      (hh _ _ _ _ _ h00) (hh _ _ _ _ _ h01) (hh _ _ _ _ _ h10) (hh _ _ _ _ _ h11)
  simpa only [mul_comm (u.2.val-u.1.val) (coeffU ℓ)] using h

#print axioms massAt_chord
#print axioms numerically_checked_cell
end Response.SATSign.DotMoment.NumericAxis

