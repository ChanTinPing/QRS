module

public import SATDotRayPieces
@[expose] public section

namespace Response.SATSign.Middle.NorthFinite.RayMoment
open Pack Arms Atom
set_option exponentiation.threshold 2000
set_option maxHeartbeats 600000
set_option maxRecDepth 3500

def rowTests (V : ℕ → ℕ → ℕ) (W : ℕ → ℕ) (Z : ℕ → ℕ → ℕ) (S : ℕ) :=
  (List.range 121).all fun T => valid (pm V) (nm W) S T (Z S T)

theorem data_spec {V : ℕ → ℕ → ℕ} {W : ℕ → ℕ} {Z : ℕ → ℕ → ℕ}
    (h : Enclosure (pm V) (nm W)) (ht : ∀ S, S < 121 → rowTests V W Z S) :
    ∀ S T : ℕ, S ≤ 120 → T ≤ 120 →
    ∃ F : Fin (S+1) → ℕ, Z S T = reverse lane F ∧ (∀ k, F k ≤ 2^372) ∧
      ∀ k : Fin (S+1), k.val ≤ T →
        moments w u v (S-k.val) (T-k.val) (k.val+2) * (grid:ℝ) + bias ≤ (F k:ℝ) := by
  intro S T hs ht'
  exact valid_spec h hs ht'
    (List.all_eq_true.mp (ht S (by omega)) T (List.mem_range.mpr (by omega)))

#print axioms data_spec
end Response.SATSign.Middle.NorthFinite.RayMoment
