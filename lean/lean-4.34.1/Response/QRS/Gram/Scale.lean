module

public import Response.QRS.Gram.Chain
@[expose] public section

/-!
# The exact interval of Gram comparison scales

Only signed real vectors are involved, not normalized records. Indefiniteness
is used to make both endpoints finite. A null-cone test gives a *real*
multiplier interval; positivity of its right endpoint is a separate test.
-/

noncomputable section
namespace Response.QRS.Gram.Scale
open Matrix Real

private theorem two_roots {a b c d e f : ℝ} (ha : 0 < a) (hc : c < 0)
    (h : ∀ t : ℝ, a + 2*b*t + c*t^2 = 0 → 0 ≤ d + e*t + f*t^2) :
    f/c ≤ d/a := by
  let w := √(b^2-a*c)
  have hw : b^2 < b^2-a*c := by linarith [mul_neg_of_pos_of_neg ha hc]
  have ws : w^2 = b^2-a*c := sq_sqrt (le_trans (sq_nonneg _) hw.le)
  let p := (b+w)/(-c)
  let n := (b-w)/(-c)
  have wp : -b < w := lt_sqrt_of_sq_lt (by rw [neg_sq]; exact hw)
  have wn : b < w := lt_sqrt_of_sq_lt hw
  have hp : 0 < p := div_pos (by linarith) (by linarith)
  have hn : n < 0 := div_neg_of_neg_of_pos (sub_neg.mpr wn) (by linarith)
  have ep : p*(-c) = b+w := div_mul_cancel₀ _ (by linarith)
  have en : n*(-c) = b-w := div_mul_cancel₀ _ (by linarith)
  have rp : a + 2*b*p + c*p^2 = 0 := by
    apply mul_left_cancel₀ hc.ne
    rw [mul_zero]
    linear_combination (w-b-p*c)*ep + ws
  have rn : a + 2*b*n + c*n^2 = 0 := by
    apply mul_left_cancel₀ hc.ne
    rw [mul_zero]
    linear_combination (-w-b-n*c)*en + ws
  have pq : p*n*c = a := by
    apply mul_left_cancel₀ hc.ne
    linear_combination (-n*c)*ep + (b+w)*en - ws
  have hx : 0 ≤ (p-n)*(d-p*n*f) := by
    have hy := sub_nonneg.mpr
      ((mul_nonpos_of_nonpos_of_nonneg hn.le (h _ rp)).trans (mul_nonneg hp.le (h _ rn)))
    convert hy using 1
    ring
  have hd := nonneg_of_mul_nonneg_right hx (by linarith : 0 < p-n)
  rw [div_le_iff_of_neg hc,div_mul_eq_mul_div,div_le_iff₀ ha]
  have he := mul_nonpos_of_nonneg_of_nonpos hd hc.le
  linear_combination he + f*pq

variable {I J : Type} [Fintype I] [Fintype J]
variable {A P : Matrix I I ℝ} {C : Matrix J J ℝ} {r : ℝ}

def q (A : Matrix I I ℝ) (z : I → ℝ) : ℝ := z ⬝ᵥ (A *ᵥ z)

def mixed (A : Matrix I I ℝ) (y z : I → ℝ) : ℝ :=
  y ⬝ᵥ (A *ᵥ z) + z ⬝ᵥ (A *ᵥ y)

theorem line (A : Matrix I I ℝ) (y z : I → ℝ) (t : ℝ) :
    q A (y+t • z) = q A y + mixed A y z*t + q A z*t^2 := by
  simp only [q,mixed,mulVec_add,mulVec_smul,add_dotProduct,smul_dotProduct,
    dotProduct_add,dotProduct_smul,smul_eq_mul]
  ring

def OnNull (A P : Matrix I I ℝ) : Prop := ∀ z, q A z = 0 → 0 ≤ q P z

def lower (A P : Matrix I I ℝ) : Set ℝ := {t | ∃ z, q A z < 0 ∧ t = q P z / q A z}
def upper (A P : Matrix I I ℝ) : Set ℝ := {t | ∃ z, 0 < q A z ∧ t = q P z / q A z}

theorem gap (h : OnNull A P) {l u : ℝ} (hl : l ∈ lower A P) (hu : u ∈ upper A P) :
    l ≤ u := by
  obtain ⟨z,hz,rfl⟩ := hl
  obtain ⟨y,hy,rfl⟩ := hu
  apply two_roots (b := mixed A y z / 2) (e := mixed P y z) hy hz
  intro t ht
  rw [←line]
  apply h
  rw [line]
  linarith only [ht]

structure Indefinite (A : Matrix I I ℝ) : Prop where
  neg : ∃ z, q A z < 0
  pos : ∃ z, 0 < q A z

theorem Indefinite.lo (ind : Indefinite A) : (lower A P).Nonempty := by
  obtain ⟨z,hz⟩ := ind.neg
  exact ⟨_,z,hz,rfl⟩

theorem Indefinite.hi (ind : Indefinite A) : (upper A P).Nonempty := by
  obtain ⟨z,hz⟩ := ind.pos
  exact ⟨_,z,hz,rfl⟩

theorem OnNull.left (h : OnNull A P) (ind : Indefinite A) : BddAbove (lower A P) := by
  obtain ⟨u,hu⟩ := ind.hi (P:=P)
  exact ⟨u,fun _ hl => gap h hl hu⟩

theorem OnNull.right (h : OnNull A P) (ind : Indefinite A) : BddBelow (upper A P) := by
  obtain ⟨l,hl⟩ := ind.lo (P:=P)
  exact ⟨l,fun _ hu => gap h hl hu⟩

theorem OnNull.interval (h : OnNull A P) (ind : Indefinite A) :
    sSup (lower A P) ≤ sInf (upper A P) := by
  exact csSup_le ind.lo fun _ hl => le_csInf ind.hi fun _ hu => gap h hl hu

theorem order_iff (a : A.IsHermitian) (p : P.IsHermitian) (ind : Indefinite A) :
    (P-r • A).PosSemidef ↔
      OnNull A P ∧ sSup (lower A P) ≤ r ∧ r ≤ sInf (upper A P) := by
  have hr : IsSelfAdjoint r := star_trivial _
  rw [Matrix.posSemidef_iff_dotProduct_mulVec, and_iff_right (p.sub (a.smul hr))]
  simp only [star_trivial,sub_mulVec,smul_mulVec,dotProduct_sub,dotProduct_smul,
    smul_eq_mul,sub_nonneg]
  change (∀ z, r * q A z ≤ q P z) ↔ _
  constructor
  · intro hh
    refine ⟨fun z hz => by simpa [hz] using hh z,csSup_le ind.lo ?_,le_csInf ind.hi ?_⟩
    · rintro _ ⟨z,hz,rfl⟩
      exact (div_le_iff_of_neg hz).mpr (hh z)
    · rintro _ ⟨z,hz,rfl⟩
      exact (le_div_iff₀ hz).mpr (hh z)
  · rintro ⟨h,hl,hu⟩ z
    rcases lt_trichotomy (q A z) 0 with hz|hz|hz
    · exact (div_le_iff_of_neg hz).mp
        ((le_csSup (h.left ind) ⟨z,hz,rfl⟩).trans hl)
    · rw [hz,mul_zero]
      exact h _ hz
    · exact (le_div_iff₀ hz).mp
        (hu.trans (csInf_le (h.right ind) ⟨z,hz,rfl⟩))

theorem real_iff (a : A.IsHermitian) (p : P.IsHermitian) (ind : Indefinite A) :
    (∃ r : ℝ, (P-r • A).PosSemidef) ↔ OnNull A P := by
  constructor
  · rintro ⟨r,hr⟩
    exact ((order_iff a p ind).mp hr).1
  · intro h
    exact ⟨_,(order_iff a p ind).mpr ⟨h,h.interval ind,le_rfl⟩⟩

theorem positive_iff (a : A.IsHermitian) (p : P.IsHermitian) (ind : Indefinite A) :
    (∃ r : ℝ, 0 < r ∧ (P-r • A).PosSemidef) ↔ OnNull A P ∧ 0 < sInf (upper A P) := by
  constructor
  · rintro ⟨r,hr,ho⟩
    obtain ⟨h,_,hu⟩ := (order_iff a p ind).mp ho
    exact ⟨h,hr.trans_le hu⟩
  · rintro ⟨h,hu⟩
    exact ⟨_,hu,(order_iff a p ind).mpr ⟨h,h.interval ind,le_rfl⟩⟩

/-- Sharper test when P has a negative direction. -/
theorem cone_iff (a : A.IsHermitian) (p : P.IsHermitian)
    (ha : ∃ z, 0 < q A z) (hp : ∃ z, q P z < 0) :
    (∃ r : ℝ, 0 < r ∧ (P-r • A).PosSemidef) ↔ (∀ z, 0 ≤ q A z → 0 ≤ q P z) := by
  constructor
  · rintro ⟨r,hr,ho⟩ z hz
    have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp ho).2 z
    rw [star_trivial,sub_mulVec,smul_mulVec,dotProduct_sub,dotProduct_smul,
      smul_eq_mul,sub_nonneg] at h
    exact (mul_nonneg hr.le hz).trans h
  · intro h
    obtain ⟨z,hz⟩ := hp
    have hn : q A z < 0 := lt_of_not_ge fun hn => hz.not_ge (h _ hn)
    have ind : Indefinite A := ⟨⟨z,hn⟩,ha⟩
    have h0 : OnNull A P := fun y hy => h y hy.ge
    apply (positive_iff a p ind).mpr
    exact ⟨h0, (div_pos_of_neg_of_neg hz hn).trans_le
      ((le_csSup (h0.left ind) ⟨z,hn,rfl⟩).trans (h0.interval ind))⟩

theorem step_iff (M : Matrix J I ℝ) (a : A.IsHermitian) (c : C.IsHermitian)
    (ha : ∃ z, 0 < q A z) (hp : ∃ z, q (Mᵀ*C*M) z < 0) :
    (∃ r, Step A C M r) ↔ (∀ z, 0 ≤ q A z → 0 ≤ q (Mᵀ*C*M) z) := by
  have p : (Mᵀ*C*M).IsHermitian := by
    rw [Matrix.IsHermitian,conjTranspose_eq_transpose_of_trivial] at *
    rw [transpose_mul,transpose_mul,transpose_transpose,c,Matrix.mul_assoc]
  rw [←cone_iff a p ha hp]
  exact ⟨fun ⟨r,h⟩ => ⟨r,h.pos,h.order⟩,fun ⟨r,h,o⟩ => ⟨r,h,o⟩⟩

end Response.QRS.Gram.Scale

#print axioms Response.QRS.Gram.Scale.order_iff
#print axioms Response.QRS.Gram.Scale.real_iff
#print axioms Response.QRS.Gram.Scale.positive_iff
#print axioms Response.QRS.Gram.Scale.step_iff
