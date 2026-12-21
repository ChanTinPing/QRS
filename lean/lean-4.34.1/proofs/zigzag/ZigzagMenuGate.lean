module

public import ZigzagMenuUniform
public import ZigzagMenuFunds
@[expose] public section

open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.MenuAnchor
open Tilt Residue FibreRepair Profile
variable {n a b x k s : ℕ} {G : Graph n} {q : ℕ × ℕ} {f : ℕ → ℕ}
  {u A B : ℕ → ℕ} {δ d w v ε D : ℝ}

variable {z κ η L e ρ : ℝ} {r : ℕ}

def gate (G : Graph n) (b k r : ℕ) (z η L e : ℝ) :=
  (((fibre (seen G (b+1))).filter (fun H => k+r < chi H ∧ z+3*η ≤ CountGate.Y b H ∧
    ¬ Shadow.excess b L H)).card:ℝ) ≤ (fibre (seen G (b+1))).card * e

set_option maxHeartbeats 500000 in
theorem gate_from_type (h : Frame n (b+1) b δ D w)
    (hc : Covered n b r z κ η L e v ρ) (hg : G ∉ CountGate.damageBad n (b+1) v ρ)
    (hk : narrow n (b+1) k) (hr : |(k:ℝ)-center n (b+1)| ≤ D)
    (hw : 1 ≤ w) (ht : D*(↑(b+1:ℕ):ℝ) ≤ L) (hp : 0 < κ)
    (T : Finset (Label n (b+1))) (hh₂ : T ⊆ seen G (b+1))
    (hT : (T, ∅) ∈ batch G (b+1) 0 (T.card,0)) (h₁ : (T.card:ℝ) ≤ D)
    (hv : fee z κ * w + 2*κ*scale n (b+1) b ≤
      log (baseMass n (b+1) k (T.card,0)) + w + bump n (b+1) b + tilt n (b+1) b * z) :
    gate G b k r z η L e := by
  let q : ℕ × ℕ := (T.card,0)
  have hh : (batch G (b+1) 0 q).Nonempty := ⟨_,hT⟩
  have hd := dimensions (by simp) hk hh
  have hd' := removal (by simp) hk hh hd
  have hj := h.cost.many _ hd.many
  obtain ⟨f,hf,_⟩ := templates hd hj G 0
  obtain ⟨hl,he⟩ := single_funds h hk hr h₁ hw hd hf hj hp
    (z:=z) hv
  have hx := hd'.bounds.2.1
  have hx' : n ≤ 2 * sites n (b+1) q := by
    exact_mod_cast (show (n:ℝ) ≤ 2*sites n (b+1) q by
      linarith only [hd'.bounds.2.2.1,Nat.cast_nonneg (α:=ℝ) (sites n (b+1) q)])
  obtain ⟨P,hP,hS,hQ,hxP,hkP,hE⟩ := global_shape hd.big hd.nonempty hd.positive
    ((Nat.cast_le.mpr hx).trans h.cost.pow) hd.optimum hd.upper hf
    (h.cost.scale _ hx' hx) (h.params hk hr h₁ hd') (h.cost.enough hd.big hd.many) hl he
  have ht' : (n:ℝ)-L ≤ sites n (b+1) q := by
    have eq : (sites n (b+1) q:ℝ)+T.card*(↑(b+1:ℕ):ℝ) = n := by
      exact_mod_cast (show sites n (b+1) q + T.card*(b+1) = n by simpa [q] using hd'.sites)
    linarith only [ht,eq,mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α:=ℝ) (b+1))]
  have ha₁ : admissible n (b+1) (sites n (b+1) q) (f b) := by
    simpa only [Nat.add_sub_cancel] using admissible_of_batch hd (by simp) hk hh hf hj
  have hh₁ : (left T (∅ : Finset (Label n (b+1+1)))).card = sites n (b+1) q :=
    sizes_of_batch hT
  have hh₃ : P.card + T.card ≤ k := by rw [hP];simpa [q] using hd.fit.le
  have H : CountGate.Actual G (sites n (b+1) q) b (f b) (Profile.slack (b+1)) r z κ η L e :=
    hc _ _ ha₁ ht' G hg
  exact @H T _ hh₁ P true k hh₂ rfl hh₃ hS hQ hxP hkP hE

#print axioms gate_from_type
set_option maxHeartbeats 420000 in
theorem gate_of_funds (h : Frame n (b+1) b δ D w)
    (hc : Covered n b r z κ η L e v ρ) (hg : G ∉ CountGate.damageBad n (b+1) v ρ)
    (hk : narrow n (b+1) k) (hr : |(k:ℝ)-center n (b+1)| ≤ D)
    (hs : (count (b+1) G:ℝ) ≤ D) (hw : 1 ≤ w) (ht : D*(↑(b+1:ℕ):ℝ) ≤ L)
    (hp : 0 < κ) (ha : 0 < Tilt.price n (b+1)) (hu : waste (b+1) G ≤ w)
    (hv : fee z κ * w + 2*κ*scale n (b+1) b ≤
      F (b+1) k G + bump n (b+1) b + tilt n (b+1) b * z) :
    gate G b k r z η L e := by
  let T := clean G (b+1)
  let q : ℕ × ℕ := (T.card,0)
  have hb := hk.1.size
  have hy := h.toRates.fits hs
  rw [mul_assoc] at hy
  have hfit : fits n (b+1) (count (b+1) G) := by unfold Tilt.fits; rw [mul_assoc];omega
  have hT := clean_batch (by omega : 2 ≤ b+1) hfit
  have h₁ : (T.card:ℝ) ≤ D := (Nat.cast_le.mpr
    (show T.card ≤ count (b+1) G from card_le_card (filter_subset _ _))).trans hs
  have h₂ : F (b+1) k G ≤ log (baseMass n (b+1) k q) + w := by
    have he : baseMass n (b+1) k q = termWeight n (b+1) k T.card := by simp [q,baseMass,remnant]
    rw [he]
    exact (single_gap hk.1 ha hfit).trans (add_le_add_right hu _)
  exact gate_from_type h hc hg hk hr hw ht hp T (filter_subset _ _) hT h₁
    (hv.trans (add_le_add_left (add_le_add_left h₂ _) _))

#print axioms gate_of_funds
end Response.Zigzag.Replica.MenuAnchor
