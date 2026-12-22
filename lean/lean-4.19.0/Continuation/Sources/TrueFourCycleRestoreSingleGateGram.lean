module

public import TrueFourCyclePrefixSignedGradientCentered
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Set
open scoped BigOperators
noncomputable section

/-- Signed fourth-index cancellation on the homogeneous field.
    Diagonal factors are zero by signedCenter, and the forecast c may differ
    from Q*p (so h=c/Q is not silently identifed with p). -/
theorem restore_single_gate_passive_gram {V : Type*} [Fintype V] [DecidableEq V]
    (A : V→V→ℝ) (p h Q ε δ : ℝ) {u v : V} (huv : u≠v)
    (hN : 2≤Fintype.card V) (hp : 0≤p) (hh : 0≤h) (_hQ : 0≤Q)
    (hε : ε∈Icc (0:ℝ) 1) (hδ : δ∈Icc (0:ℝ) 1)
    (hRel : |h-p|≤δ*p) (hA : ∀ i j,0≤A i j) (hE : |A u v|≤1)
    (hCode : |signedSquare A u v - (Fintype.card V:ℝ)*p^2| ≤ ε*(Fintype.card V:ℝ)*p^2)
    (h1 : |(∑ x,A u x)-((Fintype.card V:ℝ)-1)*p|≤ε*(Fintype.card V:ℝ)*p)
    (h2 : |(∑ x,A x v)-((Fintype.card V:ℝ)-1)*p|≤ε*(Fintype.card V:ℝ)*p) :
    |signedSquare (fun i j=>Q*signedCenter A h i j) u v| ≤
      Q^2*((3*ε+7*δ)*(Fintype.card V:ℝ)*p^2+(2+2*δ)*p) := by
  let N : ℝ := Fintype.card V
  let R := ∑ x,A u x
  let S := ∑ x,A x v
  have hN2 : 2≤N := by dsimp [N]; exact_mod_cast hN
  have hN0 : 0≤N := by linarith
  have hR0 : 0≤R := sum_nonneg (fun x _=>hA u x)
  have hS0 : 0≤S := sum_nonneg (fun x _=>hA x v)
  have hR2 : R≤2*N*p := by
    have hδ := (le_abs_self (R-(N-1)*p)).trans h1
    have hEps := mul_le_mul_of_nonneg_right hε.2 (mul_nonneg hN0 hp)
    nlinarith only [hδ,hEps,hp]
  have hS2 : S≤2*N*p := by
    have hδ := (le_abs_self (S-(N-1)*p)).trans h2
    have hEps := mul_le_mul_of_nonneg_right hε.2 (mul_nonneg hN0 hp)
    nlinarith only [hδ,hEps,hp]
  have hh2 : h≤2*p := by
    have hR := (le_abs_self (h-p)).trans hRel
    linarith only [hR,mul_le_mul_of_nonneg_right hδ.2 hp]
  have hDiff : signedSquare (signedCenter A h) u v-signedSquare (signedCenter A p) u v =
      (h-p)*(-R-S+2*A u v+(N-2)*(h+p)) := by
    rw [signedSquare_centered_exact A h huv,signedSquare_centered_exact A p huv]
    change (signedSquare A u v-h*(R+S-2*A u v)+(N-2)*h^2) -
      (signedSquare A u v-p*(R+S-2*A u v)+(N-2)*p^2)=_
    ring
  have hB : |-R-S+2*A u v+(N-2)*(h+p)|≤7*N*p+2 := by
    have hLast : 0≤(N-2)*(h+p) := mul_nonneg (by linarith) (add_nonneg hh hp)
    have hLast' : (N-2)*(h+p)≤3*N*p := calc
      _ ≤ N*(3*p) := mul_le_mul (by linarith) (by linarith) (add_nonneg hh hp) hN0
      _ = _ := by ring
    have hMid : |2*A u v|≤2 := by
      rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
      linarith only [hE]
    calc
      _ ≤ |-R-S+2*A u v|+|(N-2)*(h+p)| := abs_add_le _ _
      _ ≤ (|-R-S|+|2*A u v|)+|(N-2)*(h+p)| := add_le_add_left (abs_add_le _ _) _
      _ ≤ _ := by
        rw [show -R-S=-(R+S) by ring,abs_neg,abs_of_nonneg (add_nonneg hR0 hS0),
          abs_of_nonneg hLast]
        linarith only [hR2,hS2,hMid,hLast']
  have hDebt : |signedSquare (signedCenter A h) u v-signedSquare (signedCenter A p) u v|≤
      δ*p*(7*N*p+2) := by
    rw [hDiff,abs_mul]
    exact mul_le_mul hRel hB (abs_nonneg _) (mul_nonneg hδ.1 hp)
  have hBase := signedSquare_centered_offdiag A p huv hp hCode h1 h2 hE
  have hL : |signedSquare (signedCenter A h) u v|≤(3*ε+7*δ)*N*p^2+(2+2*δ)*p := by
    calc
      _ = |(signedSquare (signedCenter A h) u v-signedSquare (signedCenter A p) u v)+
        signedSquare (signedCenter A p) u v| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans ((add_le_add hDebt hBase).trans_eq (by ring))
  have hScale : signedSquare (fun i j=>Q*signedCenter A h i j) u v =
      Q^2*signedSquare (signedCenter A h) u v := by
    unfold signedSquare
    rw [mul_sum]
    exact sum_congr rfl (fun _ _=>by ring)
  rw [hScale,abs_mul,abs_of_nonneg (sq_nonneg Q)]
  exact mul_le_mul_of_nonneg_left hL (sq_nonneg Q)

end
end JSP960.TrueFourCycle
