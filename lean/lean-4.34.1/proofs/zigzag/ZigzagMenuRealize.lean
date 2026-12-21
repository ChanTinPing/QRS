module

public import ZigzagMenuMatch
public import ZigzagPosMomActual
@[expose] public section

open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.MenuAnchor
open Tilt Residue FibreRepair Profile
variable {n a b x k s : ℕ} {G : Graph n} {q : ℕ × ℕ} {f : ℕ → ℕ}
  {u A B : ℕ → ℕ} {δ d w v ε D : ℝ}

open Slots
variable {j : ℕ} {y z κ : ℝ}

theorem global_shape (ha : 50 ≤ b+1) (hx : 0 < x) (hk : 0 < j)
    (hn : (x:ℝ) ≤ 2^(b+1)) (hy : critical (b+1) x j y) (hu : gap (b+1) y ≤ 12)
    (hf : Shape (b+1) x j y f)
    (hs : ScaleFits (b+1) x) (hp : Parameters n (b+1) x (removedGap (b+1) x j) true)
    (hj : 200*((b+1:ℕ):ℝ)^2 ≤ j)
    (hl : 0 ≤ logMass (b+1) x f)
    (he : CountGate.leading x b (f b) z (2*κ) ≤ logMass (b+1) x f) :
    ∃ P : Finset (Block x), P.card = j ∧ Witness.Shape P b (Profile.slack (b+1)) ∧
      Witness.Profile P b true ∧ Witness.points P = x ∧ (topBlocks P b).card = f b ∧
      CountGate.Enough P b (f b) z κ := by
  let V : Block x := univ
  have hv : V.card = x := by simp [V]
  have hj' : j ≤ x := by
    rw [← hf.classes,← hf.sites]
    exact sum_le_sum fun i hi => Nat.le_mul_of_pos_left _ (mem_Ico.mp hi).1
  obtain ⟨P,hP,hF⟩ := realize f hf.classes (hf.sites.trans hv.symm)
  have hf' : Shape (b+1) V.card j y f := hv.symm ▸ hf
  have hw := block_shape hP ha hj' hn hu hf' hF
  have h₁ := Profile.assemble (V:=V) (by rw [hv];exact hs)
    (by rw [hv];exact change_core hp) hk (by rw [hv];exact hx)
    (by rw [hv];exact hy) hf' hj (by rw [hv];linarith only [hl,Nat.cast_nonneg (α:=ℝ) x])
    hP hF hw
  refine ⟨P,(mem_filter.mp hP).2.1,hw,h₁,(exact_points hP).trans hv,
    hF b (mem_Ico.mpr ⟨by omega,by omega⟩),?_⟩
  rw [CountGate.Enough,exact_mass hP hF,hv]
  exact he

#print axioms global_shape
end Response.Zigzag.Replica.MenuAnchor
