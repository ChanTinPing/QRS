module

public import SATDotNorthSignedInteger
@[expose] public section
namespace Response.SATSign.Middle.NorthFinite.RayInt
open Real

def endsOK (G b Y n v m x z g h a r D F : ℤ) : Prop :=
  0 < r ∧ 0 ≤ D ∧
  feeOK g h a (2*Y*r) (curNum G b Y n m x) (curDen G v m x) D F ∧
  feeOK g h a (2*Y*r) (curNum G b Y n m z) (curDen G v m z) D F

noncomputable def curve (G b Y n m x : ℤ) : ℝ :=
  rawCurve (1-decodeZ G b) (decodeZ Y n) (decodeZ Y x)
    (decodeZ Y (x+1)) (decodeZ Y m) (decodeZ Y (m+1))

theorem ends_ok {G b Y n v m x z g h a r D F : ℤ}
    (hG : 0 < G) (hY : 0 < Y) (hv : 0 < v) (hm : 0 < m)
    (hx : 0 ≤ x) (hz : 0 ≤ z) (hf : 0 ≤ F) (hh : 0 < h)
    (he : endsOK G b Y n v m x z g h a r D F)
    {q : ℝ} (hg : (g:ℝ)/h = q*Y) :
    ∃ k : ℝ, 0 ≤ k ∧ k ≤ curve G b Y n m x ∧ k ≤ curve G b Y n m z ∧
      shortFee q (decodeZ (2*Y*r) a) ((1/(v:ℝ))*k) (decodeZ Y D) ≤ decodeZ (Y*Y) F := by
  have hb : 0 < 2*Y*r := mul_pos (mul_pos (by decide) hY) he.1
  have hv' : (0:ℝ) < v := by exact_mod_cast hv
  have aux (u : ℤ) (hu : 0 ≤ u)
      (hfee : feeOK g h a (2*Y*r) (curNum G b Y n m u) (curDen G v m u) D F) :
      0 ≤ curve G b Y n m u ∧
      shortFee q (decodeZ (2*Y*r) a) ((1/(v:ℝ))*curve G b Y n m u) (decodeZ Y D) ≤
        decodeZ (Y*Y) F := by
    have hu' : 0 < curDen G v m u := by unfold curDen; positivity
    have hc : (curNum G b Y n m u:ℝ)/(curDen G v m u:ℝ) =
        (1/(v:ℝ))*curve G b Y n m u := cur_ok hG hY hv hm hu
    refine ⟨?_,?_⟩
    · apply nonneg_of_mul_nonneg_right _ (show (0:ℝ) < 1/v by positivity)
      rw [← hc]
      exact div_nonneg (by exact_mod_cast hfee.1) (by exact_mod_cast hu'.le)
    rw [← hc]
    exact fee_ok hY hh hb hu' he.2.1 hf hfee hg
  rcases le_total (curve G b Y n m x) (curve G b Y n m z) with h|h
  · have H := aux x hx he.2.2.1
    exact ⟨_,H.1,le_rfl,h,H.2⟩
  have H := aux z hz he.2.2.2
  exact ⟨_,H.1,h,le_rfl,H.2⟩

def pieceOK (G b Y n v t m row price tot dif p r F l u x z : ℤ) : Prop :=
  sqrtOK Y n l x ∧ sqrtOK Y n u z ∧
  ((t ≤ l ∧ endsOK G b Y n v m x z (gradNum G b Y n v m row price)
    (slopeDen G Y v m) (tot+dif) p (u-t) F) ∨
   (u ≤ t ∧ endsOK G b Y n v m x z (-(gradNum G b Y n v (m+1) row price))
    (slopeDen G Y v (m+1)) (tot+(-dif)) r (t-l) F))

theorem piece_ok {G b Y n v t m row price tot dif p r F l u x z : ℤ}
    (hG : 0 < G) (hY : 0 < Y) (hv : 0 < v) (hm : 0 < m) (hf : 0 ≤ F)
    (he : pieceOK G b Y n v t m row price tot dif p r F l u x z) :
    RayPiece (1-decodeZ G b) (decodeZ Y n) (1/(v:ℝ))
      (2*decodeZ (Y*Y) row-decodeZ (Y*Y) price) (decodeZ Y t)
      (rayHeight Y tot dif p) (rayHeight Y tot (-dif) r)
      (decodeZ (Y*Y) F) (decodeZ Y m) (decodeZ Y (m+1))
      (decodeZ Y l) (decodeZ Y u) (decodeZ Y x) (decodeZ Y (x+1))
      (decodeZ Y z) (decodeZ Y (z+1)) := by
  have hY' : (0:ℝ) < Y := by exact_mod_cast hY
  have hs (i : ℤ) (hi : 0 < i) : 0 < slopeDen G Y v i := by unfold slopeDen; positivity
  have hsub (a d : ℤ) : decodeZ Y (a-d) = decodeZ Y a - decodeZ Y d := by
    simp only [decodeZ,Int.cast_sub,sub_div]
  refine ⟨sqrt_ok hY he.1, sqrt_ok hY he.2.1,?_⟩
  rcases he.2.2 with ⟨hl,h⟩|⟨hu,h⟩
  · obtain ⟨k,h₀,h₁,h₂,h₃⟩ := ends_ok hG hY hv hm he.1.1 he.2.1.1 hf (hs m hm)
      h (grad_ok hG hY hv hm)
    rw [hsub] at h₃
    exact ⟨k,h₀,h₁,h₂,Or.inl ⟨div_le_div_of_nonneg_right (by exact_mod_cast hl) hY'.le,h₃⟩⟩
  have hm' : 0 < m+1 := by omega
  have hg := congrArg Neg.neg (grad_ok (b:=b) (n:=n) (row:=row) (price:=price) hG hY hv hm')
  rw [← neg_div,← neg_mul,← Int.cast_neg] at hg
  obtain ⟨k,h₀,h₁,h₂,h₃⟩ := ends_ok hG hY hv hm he.1.1 he.2.1.1 hf (hs (m+1) hm') h hg
  rw [hsub] at h₃
  exact ⟨k,h₀,h₁,h₂,Or.inr ⟨div_le_div_of_nonneg_right (by exact_mod_cast hu) hY'.le,h₃⟩⟩

#print axioms piece_ok
end Response.SATSign.Middle.NorthFinite.RayInt
