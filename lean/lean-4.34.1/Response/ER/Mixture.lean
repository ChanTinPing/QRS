module

public import Response.ER.Delay
@[expose] public section
open Real Finset
noncomputable section
namespace Response.ER.Delay
variable {X : Type} {T P : Step X} {A B : Op X} {p : ℝ}

/-- B adds a non-star edge, with its original mass. A adds a normalized star edge.
T discards star arrivals, while P retains them. -/
structure Split (T P : Step X) (A B : Op X) (p : ℝ) : Prop where
  pos : 0 ≤ p
  mono : Monotone B
  base : T.L = B + p • (1 : Op X)
  full : P.L = B + p • A
  commute : Commute A B

namespace Split
variable (s : Split T P A B p)
include s

theorem peel (b : X → ℝ) (k : ℕ) :
    (A^k) (P.L b) = B ((A^k) b) + p • ((A^(k+1)) b) := by
  rw [s.full,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,
    ← _root_.mul_apply_eq_comp,(s.commute.pow_left k).eq,pow_succ]
  rfl

variable (S : Set X)
  (stay : ∀ {g h : X → ℝ}, (∀ y ∈ S, g y ≤ h y) → ∀ y ∈ S, B g y ≤ B h y)
include stay

theorem lift (b g h : X → ℝ) {M : ℕ}
    (ha : ∀ k ≤ M, ∀ y ∈ S, (A^k) b y ≤ ((2:ℝ)^k • g + h) y)
    (m k : ℕ) (hm : m+k ≤ M) :
    ∀ y ∈ S, (A^k) (((P.L : Op X)^m) b) y ≤
      ((2:ℝ)^k • ((weight T p ^ m) g) + ((T.L : Op X)^m) h) y := by
  induction m generalizing k with
  | zero => simpa using ha k (by omega)
  | succ m ih =>
    rw [pow_succ' (P.L : Op X),_root_.mul_apply_eq_comp,s.peel,
      pow_succ' (weight T p),_root_.mul_apply_eq_comp,pow_succ' (T.L : Op X),_root_.mul_apply_eq_comp]
    intro x hx
    apply le_trans (add_le_add (stay (ih k (by omega)) x hx)
      (mul_le_mul_of_nonneg_left (ih (k+1) (by omega) x hx) s.pos))
    have he (f : X → ℝ) : T.L f = B f + p • f := by rw [s.base]; rfl
    have hw (f : X → ℝ) : weight T p f = T.L f + p • f := rfl
    rw [map_add,map_smul,hw,he,he]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,pow_succ (2:ℝ)]
    exact le_of_eq (by ring)

theorem at_zero (b g h : X → ℝ) {M : ℕ}
    (ha : ∀ k ≤ M, ∀ y ∈ S, (A^k) b y ≤ ((2:ℝ)^k • g + h) y)
    (m : ℕ) (hm : m ≤ M) :
    ∀ y ∈ S, ((P.L : Op X)^m) b y ≤ ((weight T p ^ m) g + ((T.L : Op X)^m) h) y := by
  simpa using s.lift S stay b g h ha m 0 (by omega)

def failed (P : Step X) (x : X) (d : X → ℝ) (m : ℕ) : Test X where
  toFun g := ((P.L : Op X)^m) (d*g) x
  map_add' a b := by simp [mul_add]
  map_smul' a b := by simp

theorem control (f d : X → ℝ) (x : X) (hx : x ∈ S) {M : ℕ} (a b : ℕ → ℝ)
    (ha : ∀ u ≤ M, ∀ g : X → ℝ, 0 ≤ g → g ≤ H T f u →
      (g = H T f u ∨ g = H T f u - H T f (u+1)) →
      ∀ k ≤ M, ∀ y ∈ S, (A^k) (d*g) y ≤ ((2:ℝ)^k • (a u • g) + (b u) • (f-H T f u)) y) :
    Controlled T f x (failed P x d) M p a b := by
  intro m hm u hu g hg hgu hcase
  have h := s.at_zero S stay _ _ _ (ha u hu g hg hgu hcase) m hm.le x hx
  simp only [map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at h
  exact h
theorem query (f d : X → ℝ) (x : X) (hx : x ∈ S) {M : ℕ} (a z : ℕ → ℝ)
    (ha : ∀ u, 0 ≤ a u) (hz : ∀ u, 0 ≤ z u) (hz' : ∀ u, z u ≤ 1/2)
    (hm : T.L f ≤ f) (hf : ∀ y, f y = 0 ∨ f y = 1)
    (hd : ∀ k y, (A^k) d y ≤ 1)
    (hi : ∀ k u, (A^k) (d * H T f u) = (A^k) d * H T f u)
    (hq : ∀ u ≤ M, ∀ k ≤ M, ∀ y ∈ S, z u ≤ H T f u y → (A^k) d y ≤ 2^k * a u) :
    Controlled T f x (failed P x d) M p a (fun u => 2*z u) := by
  apply s.control S stay _ _ _ hx
  intro u hu g hg hgu hcase k hk y hys
  have he : (A^k) (d*g) = (A^k) d * g := by
    rcases hcase with rfl|rfl
    · exact hi _ _
    · rw [mul_sub,map_sub,hi,hi,mul_sub]
  rw [he]
  simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,← mul_assoc]
  have hfu : H T f u y ≤ f y := H_anti T f hm (Nat.zero_le u) y
  have hgy : 0 ≤ g y := hg _
  by_cases h : z u ≤ H T f u y
  · exact (mul_le_mul_of_nonneg_right (hq u hu k hk y hys h) hgy).trans
      (le_add_of_nonneg_right (mul_nonneg (by have := hz u; positivity) (sub_nonneg.mpr hfu)))
  apply le_trans (b := 2*z u*(f y - H T f u y))
  · apply le_trans (mul_le_of_le_one_left hgy (hd k y))
    rcases hf y with hy|hy
    · have hy' := hgu y
      have hh : H T f u y = 0 := by linarith
      rw [hy,hh,sub_zero,mul_zero]
      linarith
    · nlinarith [hgu y,hz u,hz' u]
  · exact le_add_of_nonneg_left (by have := ha u; positivity)
end Split
end Response.ER.Delay
