module

public import Response.SAT.GDiagonalCode
@[expose] public section

/-! Outward comparison for a geometric diagonal of bilinear queries.
No rounding hypotheses are used: the ring identities and both directed
integer bounds are proved for every pair of atom indices and every shift. -/

noncomputable section
namespace Response.SAT.Frame.Diag

def Dir (u : Bool) (a b : ℝ) : Prop := if u then a ≤ b else b ≤ a

lemma Dir.scale {u : Bool} {a b : ℝ} (h : Dir u a b) {w : ℝ} (hw : 0 ≤ w) :
    Dir u (w*a) (w*b) := by
  cases u <;> simp only [Dir,Bool.false_eq_true,↓reduceIte] at * <;>
    exact mul_le_mul_of_nonneg_left h hw

lemma Dir.add {u : Bool} {a b c d : ℝ} (h : Dir u a b) (g : Dir u c d) :
    Dir u (a+c) (b+d) := by
  cases u <;> simp only [Dir,Bool.false_eq_true,↓reduceIte] at * <;>
    exact add_le_add h g

def poly (u : Bool) (x : ℝ) := 1+x+x^2+x^3+x^4*(1+(u.toNat:ℝ))

lemma poly_mono (u : Bool) {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) :
    poly u x ≤ poly u y := by
  unfold poly
  gcongr

lemma poly_nonneg (u : Bool) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ poly u x := by
  unfold poly; positivity

lemma geometric (u : Bool) {m q z a b c : ℝ}
    (hm : 0 ≤ m) (hq : 0 ≤ q) (hz : 0 ≤ z) (ht : q*z ≤ 1/2)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h₁ : Dir u m a) (h₂ : Dir u q b) (h₃ : Dir u z c) :
    Dir u (m/(1-q*z)) (a*poly u (b*c)) := by
  have hd : 0 < 1-q*z := by linarith only [ht]
  have h₄ := mul_nonneg hq hz
  cases u <;> simp only [Dir,Bool.false_eq_true,↓reduceIte] at *
  · apply le_trans (mul_le_mul h₁ (poly_mono false (mul_nonneg hb hc)
      (mul_le_mul h₂ h₃ hc hq)) (poly_nonneg _ (mul_nonneg hb hc)) hm)
    rw [le_div_iff₀ hd,mul_assoc]
    apply mul_le_of_le_one_right hm
    simp [poly]
    nlinarith only [mul_nonneg (sq_nonneg ((q*z)^2)) h₄]
  · refine le_trans ?_ (mul_le_mul h₁ (poly_mono true h₄
      (mul_le_mul h₂ h₃ hz hb)) (poly_nonneg _ h₄) ha)
    rw [div_le_iff₀ hd,mul_assoc]
    apply le_mul_of_one_le_right hm
    simp [poly]
    nlinarith only [mul_nonneg (sq_nonneg ((q*z)^2)) (sub_nonneg.mpr ht)]

lemma grid_round (u : Bool) (n d : ℕ) (hd : 0 < d) :
    Dir u ((n:ℝ)/d) (((S*n/d+u.toNat : ℕ):ℝ)/S) := by
  have hs : 0 < S := by unfold S;decide
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hs' : 0 < (S : ℝ) := by exact_mod_cast hs
  cases u
  · change ((S*n/d+0 : ℕ):ℝ)/S ≤ (n:ℝ)/d
    rw [Nat.add_zero,div_le_div_iff₀ hs' hd',mul_comm (n : ℝ)]
    exact_mod_cast Nat.div_mul_le_self (S*n) d
  · change (n:ℝ)/d ≤ ((S*n/d+1 : ℕ):ℝ)/S
    rw [div_le_div_iff₀ hd' hs',mul_comm (n : ℝ)]
    have hh : S*n < (S*n/d+1)*d :=
      (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
    exact_mod_cast hh.le

def D (i j a b u v : ℕ) := u*31^(2*i+a)*32^(2*j+b)+v*31^(2*j+b)*32^(2*i+a)
def M (i j a b : ℕ) := 7300*31^(i+j+a+b)*32^(i+j)
def Q (i j a b u v : ℕ) := u*v*31^((2*i+a)+(2*j+b))

def Grid (i : ℕ) : ℝ := (31/32)^i

lemma Grid_pos (i : ℕ) : 0 < Grid i := by unfold Grid; positivity

lemma Grid_le (i : ℕ) : Grid i ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

lemma Grid_add (i j : ℕ) : Grid (i+j) = Grid i * Grid j := pow_add _ _ _

lemma diag_ratio (i j a b u v : ℕ)
    (L R : ℝ) (hl : L = (u:ℝ)/7300 * Grid (2*i+a))
    (hr : R = (v:ℝ)/7300 * Grid (2*j+b)) :
    Grid (i+j+a+b)/(L+R) = (M i j a b : ℝ)/D i j a b u v ∧
    L*R/(L+R) = (Q i j a b u v:ℝ)/((D i j a b u v*7300:ℕ):ℝ) := by
  let W : ℝ := 7300*32^(2*i+a)*32^(2*j+b)
  have hw : 0 < W := by unfold W; positivity
  have hd : (L+R)*W = (D i j a b u v:ℝ) := by
    rw [hl,hr]; unfold D Grid W
    push_cast
    simp only [div_pow]
    field_simp
  have hm : Grid (i+j+a+b)*W = (M i j a b : ℝ) := by
    unfold Grid W M
    rw [div_pow]
    push_cast
    field_simp
    simp only [←pow_add]; congr 1;omega
  have hq : L*R*(W*7300) = (Q i j a b u v:ℝ) := by
    rw [hl,hr]; unfold Grid W Q
    push_cast
    simp only [div_pow,pow_add]
    field_simp
  rw [←hm,←hq,Nat.cast_mul,Nat.cast_ofNat,←hd,mul_assoc (L+R) W]
  exact ⟨(mul_div_mul_right _ _ hw.ne').symm,
    (mul_div_mul_right _ _ (show W*7300 ≠ 0 by positivity)).symm⟩

lemma diag_shift (i j h a b : ℕ) (c e : ℝ) (L R : ℝ)
    (hl : L = c * Grid (2*i+a)) (hr : R = e * Grid (2*j+b)) (hp : 0 < L+R) :
    Grid (i+h+(j+h)+a+b) /
      (c*Grid (2*(i+h)+a)+e*Grid (2*(j+h)+b)-
        c*Grid (2*(i+h)+a)*(e*Grid (2*(j+h)+b))) =
    (Grid (i+j+a+b)/(L+R))/(1-L*R/(L+R)*Grid (2*h)) := by
  rw [show 2*(i+h)+a=2*i+a+2*h by omega, show 2*(j+h)+b=2*j+b+2*h by omega,
      show i+h+(j+h)+a+b=i+j+a+b+2*h by omega,
      Grid_add (2*i+a), Grid_add (2*j+b),Grid_add (i+j+a+b),
      ←mul_assoc c,←mul_assoc e,←hl,←hr]
  rw [show L*Grid (2*h)+R*Grid (2*h)-L*Grid (2*h)*(R*Grid (2*h))=
      (L+R)*(1-L*R/(L+R)*Grid (2*h))*Grid (2*h) by field_simp]
  rw [mul_div_mul_right _ _ (Grid_pos _).ne',div_div]

def ok (t : Entry) : Prop := (0 < t.1 ∧ t.1 ≤ 7300) ∧ (0 < t.2.1 ∧ t.2.1 ≤ 7300)

def coeff (i j h : ℕ) (up : Bool) (t : Entry) (a b : ℕ) : ℝ :=
  let q := S*Q i j a b t.1 t.2.1/(D i j a b t.1 t.2.1*7300)+up.toNat
  let m := S*M i j a b/D i j a b t.1 t.2.1+up.toNat
  let z := S*31^(2*h)/32^(2*h)+up.toNat
  (m:ℝ)/S*poly up ((q:ℝ)/S*((z:ℝ)/S))

lemma atom_direction (i j h : ℕ) (up : Bool) (t : Entry) (ht : ok t) (a b : ℕ) :
    Dir up (Grid (i+h+(j+h)+a+b) /
      ((t.1:ℝ)/7300*Grid (2*(i+h)+a)+(t.2.1:ℝ)/7300*Grid (2*(j+h)+b)-
        (t.1:ℝ)/7300*Grid (2*(i+h)+a)*((t.2.1:ℝ)/7300*Grid (2*(j+h)+b))))
      (coeff i j h up t a b) := by
  let L := (t.1:ℝ)/7300 * Grid (2*i+a)
  let R := (t.2.1:ℝ)/7300 * Grid (2*j+b)
  have he {n : ℕ} (hn : 0 < n ∧ n ≤ 7300) (k : ℕ) :
      (n:ℝ)/7300*Grid k ∈ Set.Ioc (0:ℝ) 1 := by
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn.1
    exact ⟨mul_pos (by positivity) (Grid_pos _),
      (mul_le_of_le_one_right (by positivity) (Grid_le k)).trans
        ((div_le_one (by norm_num)).mpr (by exact_mod_cast hn.2))⟩
  have hl : L ∈ Set.Ioc (0:ℝ) 1 := he ht.1 _
  have hr : R ∈ Set.Ioc (0:ℝ) 1 := he ht.2 _
  have hp := add_pos hl.1 hr.1
  have hd : 0 < D i j a b t.1 t.2.1 := by
    have := ht.1.1
    unfold D; positivity
  have hm := (diag_ratio i j a b t.1 t.2.1 L R rfl rfl)
  have mh := grid_round up (M i j a b) _ hd
  have qh := grid_round up (Q i j a b t.1 t.2.1) _ (Nat.mul_pos hd (by decide : 0 < 7300))
  have zh := grid_round up (31^(2*h)) (32^(2*h)) (by positivity)
  rw [←hm.1] at mh
  rw [←hm.2] at qh
  rw [Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_ofNat,←div_pow] at zh
  have hq := div_nonneg (mul_nonneg hl.1.le hr.1.le) hp.le
  have hz : L*R/(L+R)*Grid (2*h) ≤ 1/2 := by
    apply le_trans (mul_le_of_le_one_right hq (Grid_le _))
    rw [div_le_div_iff₀ hp (by norm_num : (0:ℝ)<2)]
    linarith only [mul_le_of_le_one_right hl.1.le hr.2,mul_le_of_le_one_left hr.1.le hl.2]
  rw [diag_shift i j h a b _ _ L R rfl rfl hp]
  exact geometric up (div_nonneg (Grid_pos _).le hp.le) hq (Grid_pos _).le hz
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) mh qh zh

end Response.SAT.Frame.Diag
