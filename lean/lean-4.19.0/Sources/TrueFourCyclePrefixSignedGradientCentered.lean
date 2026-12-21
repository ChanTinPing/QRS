module

public import TrueFourCyclePrefixSignedGradientCoarse
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def signedCenter (A : V→V→ℝ) (p : ℝ) (u v : V) :=
  A u v - (p - if u=v then p else 0)

theorem signedSquare_centered_exact (A : V→V→ℝ) (p : ℝ) {u v : V}
    (huv : u≠v) :
    signedSquare (signedCenter A p) u v = signedSquare A u v
      - p * ((∑ x, A u x) + (∑ x, A x v) - 2*A u v)
      + ((Fintype.card V:ℝ)-2)*p^2 := by
  classical
  have H (x : V) :
      signedCenter A p u x * signedCenter A p x v =
      A u x*A x v - p*A u x - p*A x v + p^2
      + (if x=v then p*A u v - p^2 else 0)
      + (if x=u then p*A u v - p^2 else 0) := by
    by_cases hx : x=v
    · subst x
      simp [signedCenter,huv,huv.symm]
      ring
    by_cases hy : x=u
    · subst x
      simp [signedCenter,huv,huv.symm]
      ring
    simp [signedCenter,hx,hy,Ne.symm hy]
    ring
  unfold signedSquare
  simp_rw [H,sum_add_distrib,sum_sub_distrib,←mul_sum]
  simp
  ring

theorem signedSquare_centered_offdiag (A : V→V→ℝ) (p : ℝ) {u v : V}
    (huv : u≠v) {ε : ℝ}
    (hp : 0≤p)
    (hCode : |signedSquare A u v - (Fintype.card V:ℝ)*p^2| ≤ ε*(Fintype.card V:ℝ)*p^2)
    (h1 : |(∑ x, A u x) - ((Fintype.card V:ℝ)-1)*p| ≤ ε*(Fintype.card V:ℝ)*p)
    (h2 : |(∑ x, A x v) - ((Fintype.card V:ℝ)-1)*p| ≤ ε*(Fintype.card V:ℝ)*p)
    (hE : |A u v|≤1) :
    |signedSquare (signedCenter A p) u v| ≤ 3*ε*(Fintype.card V:ℝ)*p^2+2*p := by
  rw [signedSquare_centered_exact A p huv]
  let n : ℝ := Fintype.card V
  let R := (∑ x, A u x) - (n-1)*p
  let S := (∑ x, A x v) - (n-1)*p
  let D := signedSquare A u v - n*p^2
  have hL : signedSquare A u v - p*((∑ x, A u x)+(∑ x, A x v)-2*A u v)+(n-2)*p^2 =
      D - p*R - p*S + 2*p*A u v := by dsimp [D,R,S]; ring
  rw [hL]
  calc
    _ ≤ |D - p*R - p*S| + |2*p*A u v| := abs_add_le _ _
    _ ≤ (|D - p*R| + |p*S|) + |2*p*A u v| :=
      add_le_add_right (abs_sub _ _) _
    _ ≤ ((|D| + |p*R|) + |p*S|) + |2*p*A u v| :=
      add_le_add_right (add_le_add_right (abs_sub _ _) _) _
    _ ≤ _ := by
      rw [abs_mul p,abs_mul p,abs_mul (2*p),abs_of_nonneg hp,abs_of_nonneg (by positivity : 0≤2*p)]
      have hR := mul_le_mul_of_nonneg_left h1 hp
      have hS := mul_le_mul_of_nonneg_left h2 hp
      have hA := mul_le_mul_of_nonneg_left hE (by positivity : 0≤2*p)
      change |D| ≤ ε*n*p^2 at hCode
      change p*|R| ≤ p*(ε*n*p) at hR
      change p*|S| ≤ p*(ε*n*p) at hS
      nlinarith only [hCode,hR,hS,hA]

#print axioms signedSquare_centered_offdiag
end
end JSP960.TrueFourCycle
