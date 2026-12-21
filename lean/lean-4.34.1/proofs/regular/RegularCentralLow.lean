module

public import RegularPackedLow
@[expose] public section

/-! The retained low-overlap term is bounded by the mass of retained
central pairs plus a vanishing error. -/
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

def Cut (k d j : ℕ) (p δ ρ : ℝ)
    (τ : (n : ℕ) → socket n (d+1) → socket n (d+1)) (η : ℕ → ℝ)
    (good : (n : ℕ) → Sample (Star k (d+1)) n (d+1) → Prop) :=
  ∀ᶠ n in admissible (d+1), ∀ (m : ℕ) (φ : Fin m × Bool ≃ socket n (d+1)),
    (∀ a b, τ n (φ (a,b)) = φ (a,!b)) → ∀ σ, Twin.MixedCut (groupedNet φ σ)
      (survivors τ (singleTilt k d p η) good (φ.permCongr σ)) j δ ρ

private theorem correct {l : Filter ℕ} (C : ℝ) (err mass : ℕ → ℝ)
    (e : Tendsto err l (𝓝 0)) (m : Tendsto mass l (𝓝 1)) :
    Tendsto (fun n => err n + C*(1-mass n)) l (𝓝 0) := by
  simpa using e.add ((tendsto_const_nhds (x:=(1:ℝ)) |>.sub m).const_mul C)

private theorem subtract {c f g h a b : ℝ} (pack : f + g ≤ c + h)
    (eq : c * (a-b) = g) : f ≤ c*b + (h + c*(1-a)) := by linarith

set_option maxHeartbeats 600000 in
theorem central_low (pairs : ∀ᶠ n in admissible (d+1), Function.Involutive (τ n) ∧ ∀ i, τ n i ≠ i)
    (first : Normalized τ Prod.swap portPair (singleTilt k d p η) (starLaw p))
    (second : Normalized τ replicaRev replicaPort (pairTilt k d p η) (replica (starLaw p)))
    (hc : 0 < singleConstant k d p) (hc₂ : 0 < pairConstant k d p)
    (cut : Cut k d j p δ ρ τ η good)
    {e : ℕ → ℝ} (he : Tendsto e (admissible (d+1)) (𝓝 0))
    (pack : ∀ᶠ n in admissible (d+1), Packed k d n p δ τ η good (e n)) :
    let E := law τ Prod.swap portPair (singleTilt k d p η) (menuRule k (d+1)) good first.nn
    let F := law τ replicaRev replicaPort (pairTilt k d p η)
      (eitherRule (menuRule k (d+1))) (fun _ _ => True) second.nn
    ∃ err : ℕ → ℝ, Tendsto err (admissible (d+1)) (𝓝 0) ∧
      LowBound (k:=k) p j δ ρ E (fun _ ω => ω.2) F
        (singleConstant k d p) (pairConstant k d p) err := by
  intro E F
  let M (n : ℕ) := ∑ ω, F.weight n ω
  refine ⟨_,correct (pairConstant k d p) e M he second.total,?_⟩
  filter_upwards [pairs,cut,pack] with n pair ok pay
  obtain ⟨m,φ,hφ⟩ := finite_coordinates (τ n) pair.1 pair.2
  refine ⟨m,φ,fun σ => survivors τ (singleTilt k d p η) good (φ.permCongr σ),ok m φ hφ,?_,?_⟩
  · intro σ
    have eq := fibre_exact τ Prod.swap portPair (singleTilt k d p η) (menuRule k (d+1))
      good first.nn hc (exp_pos (n*warningRate k (d+1) p)) (window_flat _ _ _) (φ.permCongr σ)
    rw [survivors_card τ φ hφ σ,eq,abs_of_nonneg (by positivity)]
  · apply subtract (pay φ hφ)
    have eq := rejected_exact τ replicaRev replicaPort (pairTilt k d p η)
      (eitherRule (menuRule k (d+1))) (fun _ _ => True) second.nn hc₂
      (exp_pos (n*(2*Low.rate k (d+1) p))) (window_flat _ _ _) φ
    rw [show (n:ℝ)*(2*Low.rate k (d+1) p) = 2*n*warningRate k (d+1) p by
      unfold Low.rate warningRate; ring] at eq
    exact eq

#print axioms central_low
end Response.Regular.PairingLimit.Planted
