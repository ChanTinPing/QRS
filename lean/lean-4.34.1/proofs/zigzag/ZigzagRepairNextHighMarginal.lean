module

public import ZigzagMenuWindow
public import Response.Zigzag.Conditional
@[expose] public section

/-! On each observed fibre we need only the smallest failing budget.
This avoids summing the failure estimate over the colour range. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.Profile
open Tilt Residue MenuAnchor
variable {u A B R : ℕ → ℕ} {n a b r : ℕ} {D w ε : ℝ}

theorem least_marginal (bad : Finset (Graph n)) (he : 0 ≤ ε)
    (h : ∀ G : Graph n, G ∉ bad → ∀ k : ℕ, narrow n a k → |(k:ℝ)-center n a| ≤ D →
      w < read a b k G →
      (((fibre (seen G a)).filter (fun H => k+r < chi H)).card:ℝ) ≤ (fibre (seen G a)).card * ε) :
    fraction (misses n a b r D w \ bad) ≤ ε := by
  let Q (G : Graph n) (k : ℕ) :=
    G ∉ bad ∧ narrow n a k ∧ |(k:ℝ)-center n a| ≤ D ∧ w < read a b k G ∧ k+r < chi G
  let p (G : Graph n) := ∃ k : ℕ, Q G k
  have eq : misses n a b r D w \ bad = univ.filter p := by
    ext G
    rw [Finset.mem_sdiff,misses,Finset.mem_filter,Finset.mem_filter]
    simp only [mem_univ,true_and,Constructs,p,Q]
    push Not
    constructor
    · rintro ⟨⟨k,hk,hD,hw,hs⟩,hb⟩
      exact ⟨k,hb,hk,hD,hw,hs⟩
    · rintro ⟨k,hb,hk,hD,hw,hs⟩
      exact ⟨⟨k,hk,hD,hw,hs⟩,hb⟩
  rw [eq, fraction,div_le_iff₀ (by positivity),mul_comm]
  refine Residue.marginal (b:=a) p he ?_
  intro G hG
  let S (k : ℕ) := ∃ H : Graph n, seen H a = seen G a ∧ Q H k
  obtain ⟨k,hk⟩ := hG
  have ex : ∃ j, S j := ⟨k,G,rfl,hk⟩
  obtain ⟨F,eqF,hF,hj,hD,hw,_⟩ := Nat.find_spec ex
  have pay := h F hF (Nat.find ex) hj hD hw
  rw [eqF] at pay
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) pay
  intro H hH
  obtain ⟨hh,j,hQ⟩ := mem_filter.mp hH
  have le : Nat.find ex ≤ j := Nat.find_min' ex ⟨H,(mem_filter.mp hh).2,hQ⟩
  exact mem_filter.mpr ⟨hh,lt_of_le_of_lt (Nat.add_le_add_right le r) hQ.2.2.2.2⟩

theorem least_rare (bad : ∀ i, Finset (Graph (u i))) (hb : rare bad)
    {D w : ℕ → ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ G : Graph (u i), G ∉ bad i →
      ∀ k : ℕ, narrow (u i) (A i) k → |(k:ℝ)-center (u i) (A i)| ≤ D i →
      w i < read (A i) (B i) k G →
      (((fibre (seen G (A i))).filter (fun H => k+R i < chi H)).card:ℝ) ≤
        (fibre (seen G (A i))).card * ε) :
    rare (u:=u) fun i => misses (u i) (A i) (B i) (R i) (D i) (w i) := by
  let Q i := misses (u i) (A i) (B i) (R i) (D i) (w i)
  have hr : rare (u:=u) fun i => Q i \ bad i := by
    apply tendsto_order.2
    constructor
    · intro x hx
      exact Eventually.of_forall fun i => hx.trans_le (fraction_nonneg _)
    intro x hx
    filter_upwards [h (x/2) (by positivity)] with i hi
    exact lt_of_le_of_lt (least_marginal (bad i) (by positivity) hi) (by linarith)
  refine rare.sub (hr.add hb) (Eventually.of_forall fun i G hG => ?_)
  by_cases h' : G ∈ bad i
  · exact mem_union_right _ h'
  exact mem_union_left _ (Finset.mem_sdiff.mpr ⟨hG,h'⟩)

#print axioms least_rare
end Response.Zigzag.Replica.Profile