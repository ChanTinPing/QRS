module

public import RegularBroad
public import RegularLowError
@[expose] public section

/-! The sharp low-overlap upper bound pays simultaneously for retained
pairs and for all rejected samples of the central two-copy ensemble. -/
open Filter Finset Response.ER.Profile
open scoped Classical Topology
noncomputable section
namespace Response.Regular.PairingLimit.Planted

open Marked Equiv Real

variable {k d j : ℕ} {p δ ρ : ℝ} (g : FixedInput (Fin k) d p) (h : 20 ≤ k)
    (room : 2*k ≤ d) (s : 20*d < k^2) (a : endpoint k (3/5) ≤ p)
    (τ : (n : ℕ) → socket n (d+1) → socket n (d+1))
    (η : ℕ → ℝ)
    (good : (n : ℕ) → Sample (Star k (d+1)) n (d+1) → Prop)

def Packed (k d n : ℕ) (p δ : ℝ)
    (τ : (N : ℕ) → socket N (d+1) → socket N (d+1)) (η : ℕ → ℝ)
    (good : (N : ℕ) → Sample (Star k (d+1)) N (d+1) → Prop) (e : ℝ) :=
  ∀ {m : ℕ} (φ : Fin m × Bool ≃ socket n (d+1)), (∀ a b, τ n (φ (a,b)) = φ (a,!b)) →
    let S σ := survivors τ (singleTilt k d p η) good (φ.permCongr σ)
    let T σ := missing τ (pairTilt k d p η) (φ.permCongr σ)
    let R := exp (2*n*warningRate k (d+1) p)
    permAvg (fun σ => ((Twin.low (groupedNet φ σ) (S σ) δ).card:ℝ)) / R +
      permAvg (fun σ => ((T σ).card:ℝ)) / R ≤ pairConstant k d p + e

include g h room s a in
theorem packed_low (lo : LowOverlap (Fin k) d p (5*δ))
    (large : (k:ℝ)⁻¹ < 5*δ) (small : Tendsto η (admissible (d+1)) (𝓝 0))
    (central : Central (d:=d+1) (singleTilt k d p η) (starLaw p))
    (ok : ∀ᶠ n in admissible (d+1), ∀ x : Fin n → Star k (d+1),
      singleTilt k d p η n (histogram x) ≠ 0 → viable x) :
    ∃ err : ℕ → ℝ, Tendsto err (admissible (d+1)) (𝓝 0) ∧
      ∀ᶠ n in admissible (d+1), Packed k d n p δ τ η good (err n) := by
  apply error_sequence inf_le_left (fun n => Packed k d n p δ τ η good)
  · intro n u v huv hu m φ hφ
    exact (hu φ hφ).trans (add_le_add le_rfl huv)
  intro ε he
  obtain ⟨t,ht,lim⟩ := Channel.second_limit g h room s a lo
    (b:=pairConstant k d p + ε) (lt_add_of_pos_right _ he)
  filter_upwards [lim.filter_mono inf_le_left, packing τ (singleTilt k d p η) good
    g ht large central small ok] with n pay pack
  intro m φ hφ S T R
  let U := Broad k d n p t φ
  have up := pay φ (Fintype.card_fin n) ht le_rfl U (fun _ => Subset.rfl)
  rw [show (n:ℝ)*(2*Low.rate k (d+1) p) = 2*n*warningRate k (d+1) p by
    unfold Low.rate warningRate; ring] at up
  exact (average_pack (fun σ => (Twin.low (groupedNet φ σ) (S σ) δ).card) (fun σ => (T σ).card)
    (fun σ => (Twin.low (groupedNet φ σ) (U σ) δ).card) (pack φ hφ) R (exp_pos _)).trans up

#print axioms packed_low
end Response.Regular.PairingLimit.Planted
