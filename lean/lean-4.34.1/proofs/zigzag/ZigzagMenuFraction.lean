module

public import ZigzagMenuGate
public import ZigzagMenuBand
public import Response.Zigzag.Conditional
@[expose] public section

open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.MenuAnchor
open Tilt Residue FibreRepair Profile
variable {n a b x k s : ℕ} {G : Graph n} {q : ℕ × ℕ} {f : ℕ → ℕ}
  {u A B : ℕ → ℕ} {δ d w v ε D : ℝ}

variable {z L e : ℝ} {r : ℕ}

theorem band_fraction (bad : Finset (Graph n)) (he : 0 ≤ e)
    (ha : a = b+1)
    (hx : ∀ H : Graph n, H ∉ bad → ¬ Shadow.excess b L H)
    (h : ∀ H : Graph n, H ∉ bad → ∀ k : ℕ, narrow n a k → |(k:ℝ)-center n a| ≤ D →
      ε*scale n a b < read a b k H → CountGate.Y b H ≤ z+5*(ε/16) →
      gate H b k r z (ε/16) L e) :
    fraction (band n a b r D ε z \ bad) ≤ e := by
  subst a
  let Q (H : Graph n) (k : ℕ) :=
    H ∉ bad ∧ narrow n (b+1) k ∧ |(k:ℝ)-center n (b+1)| ≤ D ∧
      ε*scale n (b+1) b < read (b+1) b k H ∧ k+r < chi H ∧
      z+3*(ε/16) ≤ CountGate.Y b H ∧ CountGate.Y b H ≤ z+5*(ε/16)
  let p (H : Graph n) := ∃ k : ℕ, Q H k
  have eq : band n (b+1) b r D ε z \ bad = univ.filter p := by
    ext H
    rw [Finset.mem_sdiff,band,Finset.mem_filter,misses,Finset.mem_filter,Finset.mem_filter]
    simp only [mem_univ,true_and,Constructs,p,Q]
    push Not
    constructor
    · rintro ⟨⟨⟨k,hk,hD,hw,hs⟩,hl,hu⟩,hb⟩
      exact ⟨k,hb,hk,hD,hw,hs,hl,hu⟩
    · rintro ⟨k,hb,hk,hD,hw,hs,hl,hu⟩
      exact ⟨⟨⟨k,hk,hD,hw,hs⟩,hl,hu⟩,hb⟩
  rw [eq,fraction,div_le_iff₀ (by positivity),mul_comm]
  refine Residue.marginal (b:=b+1) p he ?_
  intro G hG
  let S (k : ℕ) := ∃ H : Graph n, seen H (b+1) = seen G (b+1) ∧ Q H k
  obtain ⟨k,hk⟩ := hG
  have ex : ∃ j, S j := ⟨k,G,rfl,hk⟩
  obtain ⟨F,eqF,hF,hj,hD,hw,_,_,hu⟩ := Nat.find_spec ex
  have pay := h F hF (Nat.find ex) hj hD hw hu
  rw [gate,eqF] at pay
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) pay
  intro H hH
  obtain ⟨hh,j,hQ⟩ := mem_filter.mp hH
  have le : Nat.find ex ≤ j := Nat.find_min' ex ⟨H,(mem_filter.mp hh).2,hQ⟩
  exact mem_filter.mpr ⟨hh,lt_of_le_of_lt (Nat.add_le_add_right le r) hQ.2.2.2.2.1,
    hQ.2.2.2.2.2.1,hx H hQ.1⟩

#print axioms band_fraction
end Response.Zigzag.Replica.MenuAnchor
