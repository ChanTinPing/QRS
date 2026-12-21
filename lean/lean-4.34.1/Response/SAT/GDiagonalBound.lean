module

public import Response.SAT.GDiagonalAtom
public import Response.SAT.GMenu
@[expose] public section

noncomputable section
namespace Response.SAT.Frame.Diag
open GridMenu

def evaluate (h : ℕ) (up : Bool) (f : ℕ → ℕ) : ℝ :=
  let z := S*31^(2*h)/32^(2*h)+up.toNat
  ((f 0*S^8 + f 1*z*S^6 + f 2*z^2*S^4 + f 3*z^3*S^2 + f 4*z^4*(1+up.toNat) : ℕ):ℝ) / (S:ℝ)^9

lemma evaluate_add (h : ℕ) (up : Bool) (f g : ℕ → ℕ) :
    evaluate h up (fun k => f k + g k) = evaluate h up f + evaluate h up g := by
  unfold evaluate
  dsimp only
  push_cast
  ring

lemma evaluate_scale (h : ℕ) (up : Bool) (w : ℕ) (f : ℕ → ℕ) :
    evaluate h up (fun k => w*f k) = (w:ℝ) * evaluate h up f := by
  unfold evaluate
  dsimp only
  push_cast
  ring

lemma directed_sum {X : Type} (h : ℕ) (up : Bool) (L : List X)
    (f : X → ℝ) (g : ℕ → X → ℕ)
    (ok : ∀ t ∈ L, Dir up (f t) (evaluate h up (fun k => g k t))) :
    Dir up (L.map f).sum (evaluate h up (fun k => (L.map (g k)).sum)) := by
  induction L with
  | nil => simp [Dir,evaluate]
  | cons x L ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [evaluate_add]
    exact (ok x (by simp)).add (ih (fun t ht => ok t (by simp [ht])))

lemma evaluate_layer (i j h : ℕ) (up : Bool) (t : Entry) (x y : ℕ × ℕ) :
    evaluate h up (fun k => layer i j up k t x y) =
      (x.2:ℝ)*y.2 * coeff i j h up t x.1 y.1 := by
  let q := S*Q i j x.1 y.1 t.1 t.2.1/(D i j x.1 y.1 t.1 t.2.1*7300)+up.toNat
  let m := S*M i j x.1 y.1/D i j x.1 y.1 t.1 t.2.1+up.toNat
  let z := S*31^(2*h)/32^(2*h)+up.toNat
  change evaluate h up (fun k => x.2*y.2*m*q^k) =
    (x.2:ℝ)*y.2*((m:ℝ)/S*poly up ((q:ℝ)/S*((z:ℝ)/S)))
  change (((x.2*y.2*m*q^0*S^8 + x.2*y.2*m*q^1*z*S^6 + x.2*y.2*m*q^2*z^2*S^4 +
    x.2*y.2*m*q^3*z^3*S^2 + x.2*y.2*m*q^4*z^4*(1+up.toNat):ℕ):ℝ)/(S:ℝ)^9) = _
  have hs : 0 < (S:ℝ) := by unfold S; positivity
  unfold poly
  push_cast
  field_simp

lemma map_mass {X : Type} (L : List X) (f : X → ℝ) (a : ℝ) :
    a*(L.map f).sum = (L.map fun t => a*f t).sum := by
  induction L with
  | nil => simp
  | cons x L ih => simp only [List.map_cons,List.sum_cons,mul_add,ih]

lemma unroll (i j h : ℕ) (up : Bool) (L : List Entry) (okL : ∀ t ∈ L, ok t) :
    Dir up (10^16 * bundle (Grid (2*(i+h))) (Grid (2*(j+h))) L)
      ((leg i j h up L:ℝ)/(S:ℝ)^9) := by
  change Dir up (10^16 * bundle (Grid (2*(i+h))) (Grid (2*(j+h))) L)
      (evaluate h up (fun k => group i j up k L))
  unfold bundle group
  rw [map_mass]
  apply directed_sum
  intro t ht
  have hv {n : ℕ} (hn : 0<n ∧ n ≤ 7300) :
      (n:ℝ)/7300 ∈ Set.Ioc (0:ℝ) 1 := by
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn.1
    exact ⟨by positivity,(div_le_one (by norm_num)).mpr (by exact_mod_cast hn.2)⟩
  have hg := okL t ht
  simp only [part,fastsum_eq]
  rw [evaluate_scale,Grid,Grid,panel_eq _ _ (hv hg.1) (hv hg.2),
    mul_left_comm (10^16:ℝ),mul_div_cancel₀ _ (by norm_num : (10:ℝ)^16 ≠ 0)]
  apply Dir.scale _ (by positivity)
  apply directed_sum
  intro x _
  apply directed_sum
  intro y _
  rw [evaluate_layer]
  exact (atom_direction i j h up t hg x.1 y.1).scale (by positivity)

lemma base_ok : ∀ t ∈ baseP, ok t := by unfold ok; decide +kernel
lemma pos_ok : ∀ t ∈ onP, ok t := by unfold ok; decide +kernel
lemma neg_ok : ∀ t ∈ onN, ok t := by unfold ok; decide +kernel

lemma ceil_coverage (a b d : ℕ) (hd : 0 < d) : a ≤ b+d*((a-b+d-1)/d) := by
  have h := Nat.lt_mul_div_succ (a-b+d-1) hd
  rw [mul_add,mul_one] at h
  omega

lemma price_up (i j h : ℕ) :
    priceZ mini true (Grid (2*(i+h))) (Grid (2*(j+h))) ≤ (bill i j h:ℝ)/10^10 := by
  have h₁ := unroll i j h true onP pos_ok
  have h₂ := unroll i j h false onN neg_ok
  simp only [Dir,Bool.false_eq_true,↓reduceIte] at h₁ h₂
  have h₃ : 10^10*leg i j h true onP ≤
      10^10*leg i j h false onN + 315292500000000000*10^16*S^9*bill i j h :=
    ceil_coverage _ _ _ (by unfold S; positivity)
  have h₄ := Nat.cast_le (α := ℝ) |>.mpr h₃
  unfold S at h₁ h₂ h₄
  push_cast at h₁ h₂ h₄
  rw [price_true]
  linarith only [h₁,h₂,h₄]

lemma price_base {j : ℕ} (hj : ends j = true) :
    priceZ mini false 1 (Grid (2*j)) ≤ (single j:ℝ)/10^10 := by
  have h₁ := unroll 0 j 0 true baseP base_ok
  have h₂ := Nat.cast_le (α := ℝ) |>.mpr (of_decide_eq_true hj).1
  simp only [Dir,↓reduceIte,mul_zero,Grid,pow_zero,add_zero] at h₁
  unfold S at h₁ h₂
  push_cast at h₁ h₂
  rw [price_false,Grid]
  linarith only [h₁,h₂]

end Response.SAT.Frame.Diag
