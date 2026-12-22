module

public import SATDotNorthSignedCheck
@[expose] public section
namespace Response.SATSign.Middle.NorthFinite.RayInt

instance {G b Y n v t x row price fixed : ℤ} :
    Decidable (baseOK G b Y n v t x row price fixed) := by unfold baseOK; infer_instance
instance {Y n y x : ℤ} : Decidable (sqrtOK Y n y x) := by unfold sqrtOK; infer_instance
instance {g h a b k l D F : ℤ} :
    Decidable (feeOK g h a b k l D F) := by unfold feeOK; infer_instance
instance {G b Y n v m x z g h a r D F : ℤ} :
    Decidable (endsOK G b Y n v m x z g h a r D F) := by unfold endsOK; infer_instance
instance {G b Y n v t m row price tot dif p r F l u x z : ℤ} :
    Decidable (pieceOK G b Y n v t m row price tot dif p r F l u x z) := by
  unfold pieceOK; infer_instance

/-- Integer-only row test. The caller supplies the root floors and fees as
witnesses. There are N+1 scalar segments; zero-length ones are allowed. -/
def rowOK (G b Y n v price row tot dif t lo hi p r fixed F m : ℤ)
    (N : ℕ) (s x : ℕ → ℤ) : Prop :=
  0 < n ∧ 0 < v ∧ 0 ≤ lo ∧ lo ≤ t ∧ t ≤ hi ∧
  0 ≤ p ∧ 0 ≤ r ∧ (t < hi → 0 < p) ∧ (lo < t → 0 < r) ∧ 0 ≤ F ∧
  n ≤ m ∧ sqrtOK Y n t m ∧ baseOK G b Y n v t m row price fixed ∧
  s 0 = lo ∧ s (N+1) = hi ∧
  ∀ j : Fin (N+1), pieceOK G b Y n v t m row price tot dif p r F
    (s j.val) (s (j.val+1)) (x j.val) (x (j.val+1))

instance {G b Y n v price row tot dif t lo hi p r fixed F m : ℤ}
    {N : ℕ} {s x : ℕ → ℤ} :
    Decidable (rowOK G b Y n v price row tot dif t lo hi p r fixed F m N s x) := by
  unfold rowOK; infer_instance

theorem row_ok {G b Y n v price row tot dif t lo hi p r fixed F m : ℤ}
    {N : ℕ} {s x : ℕ → ℤ}
    (hG : 0 < G) (hY : 0 < Y)
    (he : rowOK G b Y n v price row tot dif t lo hi p r fixed F m N s x) :
    DecodedRayRow (1-decodeZ G b) Y (Y*Y) (Y*Y) n v price row tot dif
      t lo hi p r fixed F := by
  obtain ⟨hn,hv,hlo,hl,hu,hp,hr,hp0,hr0,hf,hM,hs,hb,h₀,h₁,hc⟩ := he
  have hY' : (0:ℝ) < Y := by exact_mod_cast hY
  have hd {a d : ℤ} (h : a ≤ d) : decodeZ Y a ≤ decodeZ Y d :=
    div_le_div_of_nonneg_right (by exact_mod_cast h) hY'.le
  have hlt {a d : ℤ} (h : decodeZ Y a < decodeZ Y d) : a < d := by
    by_contra! he'
    exact (not_lt_of_ge (hd he')) h
  refine ⟨div_pos (by exact_mod_cast hn) hY',
    div_nonneg zero_le_one (by exact_mod_cast hv.le),
    div_nonneg (by exact_mod_cast hlo) hY'.le,⟨hd hl,hd hu⟩,
    by exact_mod_cast hp,by exact_mod_cast hr,?_,?_,?_,?_⟩
  · intro hi'
    exact_mod_cast hp0 (hlt hi')
  · intro lo'
    exact_mod_cast hr0 (hlt lo')
  · exact div_nonneg (by exact_mod_cast hf) (by exact_mod_cast (mul_pos hY hY).le)
  refine ⟨_,_,hd hM,sqrt_ok hY hs,base_ok hG hY hv hb,
    N,(fun j => decodeZ Y (s j)),(fun j => decodeZ Y (x j)),(fun j => decodeZ Y (x j+1)),
    congrArg (decodeZ Y) h₀, congrArg (decodeZ Y) h₁,?_⟩
  intro j hj
  exact piece_ok hG hY hv (hn.trans_le hM) hf (hc ⟨j,Nat.lt_succ_of_le hj⟩)

#print axioms row_ok
end Response.SATSign.Middle.NorthFinite.RayInt
