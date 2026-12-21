module

public import ZigzagPosMomSide
@[expose] public section

/-! Sparse contribution to the actual second moment, averaged over
arbitrary templates of equal size on two possibly different residues.
The mask can depend jointly on both permutations. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair
open Residue

theorem sparse_mask_flip {I J : Type} [Fintype I] [Fintype J]
    (Ω : I → J → Prop) (F : J → I → ℝ) :
    (∑ i, ∑ j ∈ univ.filter (Ω i), F j i) =
      ∑ j, ∑ i ∈ univ.filter (fun i => Ω i j), F j i := by
  simp_rw [sum_filter]
  rw [sum_comm]

set_option maxHeartbeats 1300000 in
theorem cross_sparse_window {n x k b : ℕ → ℕ} {a d p ε : ℝ}
    (h : Peak n b a) (g : Peak x b d) (hx : OrderAt n (fun i => (x i:ℝ)) 1)
    (hk : OrderAt x (fun i => (k i:ℝ)) 1)
    (ht : OrderAt n (fun i => topTilt (x i) (k i) (b i)) p)
    (ha : 6/5 < a) (hd : 3/2 < d) (pneg : p < 0) (phase : a+p < 6/5)
    (close : a+2*p < 1) (triple : 2*a+3*p < 2) (ep : 0 < ε) :
    ∀ᶠ i in atTop, ∀ (V V' : Block (n i)) (P Q : Finset (Block (n i))) (f L : ℕ),
      OnResidue P V (x i) (b i) (k i) f → OnResidue Q V' (x i) (b i) (k i) f →
      4*b i*L ≤ x i → ∀ (Ω : Equiv.Perm V → Equiv.Perm V' → Prop),
      (∀ σ τ, Ω σ τ → sparseSide V' (Slots.rename σ.symm P) Q (b i) L τ) →
      (∀ σ τ, Ω σ τ → sparseSide V (Slots.rename τ.symm Q) P (b i) L σ) →
      let β := topTilt (x i) (k i) (b i)
      let θ := lowSingleField (x i) (k i) (b i) f 1
      (∑ σ, ∑ τ ∈ univ.filter (Ω σ),
        doubleMass (Slots.rename σ.symm P) (Slots.rename τ.symm Q) V V' (b i) θ β /
          (singleMass (Slots.rename σ.symm P) V (b i) θ β *
            singleMass (Slots.rename τ.symm Q) V' (b i) θ β)) ≤
        (1+ε)*((x i).factorial:ℝ)^2 := by
  let η := log (1+ε)/3
  have ηp : 0 < η := div_pos (log_pos (by linarith)) (by norm_num)
  have ηeq : exp (3*η) = 1+ε := by
    rw [show 3*η = log (1+ε) by unfold η; ring, exp_log (by positivity)]
  have s := oriented_window g hk hd ηp
  have m := cross_mass_window h g hx hk ht ha (by linarith) pneg phase close triple ηp
  filter_upwards [peak_geometry g,s,m] with i geo side pair V V' P Q f L p₁ p₂ room Ω left right
  intro β θ
  let A (σ : Equiv.Perm V) := Slots.rename σ.symm P
  let B (τ : Equiv.Perm V') := Slots.rename τ.symm Q
  let R (σ : Equiv.Perm V) (τ : Equiv.Perm V') :=
    doubleMass (A σ) (B τ) V V' (b i) θ β /
      (singleMass (A σ) V (b i) θ β * singleMass (B τ) V' (b i) θ β)
  let U (σ : Equiv.Perm V) (τ : Equiv.Perm V') :=
    orientedCost (A σ) (B τ) V V' (x i) (b i) (k i) f η
  let W (τ : Equiv.Perm V') (σ : Equiv.Perm V) :=
    orientedCost (B τ) (A σ) V' V (x i) (b i) (k i) f η
  have point (σ : Equiv.Perm V) (τ : Equiv.Perm V') :
      2*R σ τ ≤ U σ τ + W τ σ := by
    have a₁ := p₁.moved σ.symm
    have a₂ := p₂.moved τ.symm
    have e := pair (A σ) (B τ) V V' f p₁.size p₂.size a₁.sub a₂.sub
      a₁.dis a₂.dis a₁.cap a₂.cap a₁.edges a₂.edges p₁.edge_le (p₁.top_le (by omega))
    have sp : 0 < singleMass (A σ) V (b i) θ β := graphMass_pos _ _ _
    have sq : 0 < singleMass (B τ) V' (b i) θ β := graphMass_pos _ _ _
    refine le_trans ?_ (leading_amgm a₁.sub a₂.sub (x i) (b i) (k i) f η)
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (mul_pos sp sq)).mpr (by
      rw [mul_comm]
      exact e)) (by norm_num)
  have h₁ : (∑ σ, ∑ τ ∈ univ.filter (Ω σ), U σ τ) ≤ exp (3*η)*((x i).factorial:ℝ)^2 :=
    side (n i) V V' P Q f L p₁ p₂ room Ω left
  have h₂ : (∑ σ, ∑ τ ∈ univ.filter (Ω σ), W τ σ) ≤ exp (3*η)*((x i).factorial:ℝ)^2 := by
    rw [sparse_mask_flip Ω W]
    exact side (n i) V' V Q P f L p₂ p₁ room (fun τ σ => Ω σ τ) (fun τ σ => right σ τ)
  rw [ηeq] at h₁ h₂
  have tot : 2*(∑ σ, ∑ τ ∈ univ.filter (Ω σ), R σ τ) ≤
      (∑ σ, ∑ τ ∈ univ.filter (Ω σ), U σ τ) + (∑ σ, ∑ τ ∈ univ.filter (Ω σ), W τ σ) := by
    simp only [mul_sum,← sum_add_distrib]
    exact sum_le_sum fun σ _ => sum_le_sum fun τ _ => point σ τ
  change (∑ σ, ∑ τ ∈ univ.filter (Ω σ), R σ τ) ≤ _
  linarith only [tot,h₁,h₂]

#print axioms cross_sparse_window

end Response.Zigzag.Replica.FibreRepair
