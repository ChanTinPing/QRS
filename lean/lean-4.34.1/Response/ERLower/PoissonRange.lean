module

public import Response.ERLower.PoissonTail
@[expose] public section

/-! A scalar reducer for a finite-degree estimate valid on a central band
and a polynomially/exponentially weighted charge outside the band. -/
open Finset Real Response.ER
open scoped Classical
noncomputable section
namespace Response.ERLower

def degreeTailPrice (d r θ b : ℝ) :=
  exp (d*(r*exp θ-1)-b)*(d*(r*exp θ)*(d*(r*exp θ)+1))

theorem poisson_window_bound {d r a c : ℝ} (hd : 0≤d) (hr : 0≤r) (ha : 0≤a) (hc : 0≤c)
    (θ lo hi : ℝ) (hθ : 0≤θ) (F : ℕ → ℝ) (hF : ∀ j,0≤F j)
    (hglob : ∀ j,F j≤a*r^j*(j:ℝ)^2)
    (hband : ∀ j : ℕ,lo≤(j:ℝ) → (j:ℝ)≤hi → F j≤c) :
    (∑' j,poissonMass d j*F j) ≤
      c+a*(degreeTailPrice d r θ (θ*hi)+degreeTailPrice d r (-θ) (-θ*lo)) := by
  let w : ℕ → ℝ := fun j => poissonMass d j*r^j*(j:ℝ)^2
  let U : ℕ → ℝ := fun j => if θ*hi≤θ*(j:ℝ) then w j else 0
  let L : ℕ → ℝ := fun j => if -θ*lo≤(-θ)*(j:ℝ) then w j else 0
  let p : ℕ → ℝ := fun j => poissonMass d j*F j
  let z : ℕ → ℝ := fun j => poissonMass d j*c
  have hw : Summable w := (poisson_tilt_square hd hr).summable
  have hw₀ (j : ℕ) : 0≤w j := mul_nonneg
    (mul_nonneg (mass_nonneg hd _) (pow_nonneg hr _)) (sq_nonneg _)
  have hU : Summable U := Summable.of_nonneg_of_le
    (fun j => by unfold U; split; exact hw₀ j; exact le_rfl)
    (fun j => by unfold U; split; exact le_rfl; exact hw₀ j) hw
  have hL : Summable L := Summable.of_nonneg_of_le
    (fun j => by unfold L; split; exact hw₀ j; exact le_rfl)
    (fun j => by unfold L; split; exact le_rfl; exact hw₀ j) hw
  have hp : Summable p := Summable.of_nonneg_of_le
    (fun j => mul_nonneg (mass_nonneg hd _) (hF j))
    (fun j => by
      have h := mul_le_mul_of_nonneg_left (hglob j) (mass_nonneg hd j)
      change p j≤a*w j
      unfold p w
      calc
        _ ≤ _ := h
        _ = _ := by ring)
    (hw.mul_left _)
  have hz : HasSum z c := by simpa using (mass_total hd).mul_right c
  have hpt (j : ℕ) : p j≤z j+(a*U j+a*L j) := by
    have hu₀ : 0≤U j := by unfold U; split; exact hw₀ j; exact le_rfl
    have hl₀ : 0≤L j := by unfold L; split; exact hw₀ j; exact le_rfl
    have hz₀ : 0≤z j := mul_nonneg (mass_nonneg hd _) hc
    have hg (h : U j=w j ∨ L j=w j) : p j≤z j+(a*U j+a*L j) := by
      have h' : p j≤a*w j := (mul_le_mul_of_nonneg_left (hglob j) (mass_nonneg hd j)).trans_eq (by unfold w; ring)
      rcases h with h|h
      · rw [h]
        linarith only [h',hz₀,mul_nonneg ha hl₀]
      · rw [h]
        linarith only [h',hz₀,mul_nonneg ha hu₀]
    by_cases h : lo≤(j:ℝ) ∧ (j:ℝ)≤hi
    · have h' := mul_le_mul_of_nonneg_left (hband j h.1 h.2) (mass_nonneg hd j)
      exact h'.trans (le_add_of_nonneg_right (add_nonneg (mul_nonneg ha hu₀) (mul_nonneg ha hl₀)))
    · by_cases h' : hi≤(j:ℝ)
      · exact hg (Or.inl (if_pos (mul_le_mul_of_nonneg_left h' hθ)))
      · have h'' : (j:ℝ)≤lo := by
          by_contra hn
          exact h ⟨le_of_lt (lt_of_not_ge hn),le_of_lt (lt_of_not_ge h')⟩
        exact hg (Or.inr (if_pos (mul_le_mul_of_nonpos_left h'' (neg_nonpos.mpr hθ))))
  have hm := hp.tsum_le_tsum hpt (hz.summable.add ((hU.mul_left a).add (hL.mul_left a)))
  rw [hz.summable.tsum_add ((hU.mul_left a).add (hL.mul_left a)),
      (hU.mul_left a).tsum_add (hL.mul_left a),tsum_mul_left,tsum_mul_left,hz.tsum_eq] at hm
  have h1 : (∑' j,U j) ≤ degreeTailPrice d r θ (θ*hi) := poisson_signed_degree_tail hd hr θ (θ*hi)
  have h2 : (∑' j,L j) ≤ degreeTailPrice d r (-θ) (-θ*lo) := poisson_signed_degree_tail hd hr (-θ) (-θ*lo)
  refine hm.trans ?_
  rw [mul_add]
  linarith only [mul_le_mul_of_nonneg_left h1 ha,mul_le_mul_of_nonneg_left h2 ha]

end Response.ERLower

#print axioms Response.ERLower.poisson_window_bound
