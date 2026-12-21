module

public import ZigzagProfileSupport
public import ZigzagRepairNextWindow
@[expose] public section

/-! Realize the rounded histogram with exactly the class-width input
required by the one-sided screening estimate. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.Profile
open Residue FibreRepair
variable {n b k : ℕ} {V : Block n} {y : ℝ} {f : ℕ → ℕ}

def slack (b : ℕ) := 64 + 2*Nat.sqrt b

theorem slack_small {u B : ℕ → ℕ} {a : ℝ} (h : Peak u B a) :
    Tendsto (fun i => (slack (B i):ℝ)/B i) atTop (𝓝 0) := by
  have h1 := (tendsto_const_nhds (x:=(64:ℝ))).div_atTop h.big
  have h2 := (tendsto_const_nhds (x:=(2:ℝ))).div_atTop (Real.tendsto_sqrt_atTop.comp h.big)
  have hh := h1.add h2
  rw [zero_add] at hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
  · exact Eventually.of_forall fun _ => by positivity
  filter_upwards [h.small.pos] with i hi
  simp only [slack,Nat.cast_add,Nat.cast_ofNat,Nat.cast_mul,Function.comp_apply,add_div]
  apply add_le_add_right
  have hp : (Nat.sqrt (B i):ℝ) ≤ √(B i) := by
    apply Real.le_sqrt (by positivity) hi.le |>.mpr
    rw [sq]
    exact_mod_cast Nat.sqrt_le (B i)
  rw [div_le_div_iff₀ hi (Real.sqrt_pos.mpr hi)]
  nlinarith [mul_le_mul_of_nonneg_right hp (Real.sqrt_nonneg (B i)),Real.sq_sqrt hi.le]

theorem block_shape {P : Finset (Block n)}
    (hp : P ∈ parts V b k) (hb : 50 ≤ b) (hk : k ≤ n) (hn : (n:ℝ) ≤ 2^b)
    (hg : Tilt.gap b y ≤ 12) (hf : Shape b V.card k y f)
    (hm : ∀ i ∈ Ico 1 b, multiplicity P i = f i) :
    Witness.Shape P (b-1) (slack b) := by
  obtain ⟨hs,hsize,_,hd⟩ := mem_filter.mp hp
  have he (D : Block n) (h : D ∈ P) : D.card ∈ Ico 1 b :=
    (mem_filter.mp (mem_powerset.mp hs h)).2
  refine ⟨fun D hD U hU => hd D hD U hU,hsize.le.trans hk,?_,?_⟩
  · intro D hD
    have := (mem_Ico.mp (he D hD)).2
    omega
  intro D hD
  apply support hb hg hf ((Nat.cast_le.mpr hk).trans hn) (he D hD)
  rw [← hm _ (he D hD)]
  exact card_pos.mpr ⟨D,mem_filter.mpr ⟨hD,rfl⟩⟩

#print axioms block_shape
#print axioms slack_small
end Response.Zigzag.Replica.Profile
