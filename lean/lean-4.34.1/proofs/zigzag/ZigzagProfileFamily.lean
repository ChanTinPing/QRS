module

public import ZigzagProfileMargin
@[expose] public section

/-! Output a realizable common shape for all the selections in an
adaptive menu type. No assumption on the number of distinct residues. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.Profile
open Tilt Residue FibreRepair
variable {n b m k : ℕ} {G : Graph n} {q : ℕ × ℕ} {w : ℝ} {upper : Bool}

def Prepared (G : Graph n) (b m k : ℕ) (q : ℕ × ℕ) (w : ℝ) (upper : Bool) :=
  ∃ f : ℕ → ℕ, Shape b (sites n b q) (colors k q) (saddle n b k q) f ∧
    roomy b (colors k q) ∧ ∀ T ∈ batch G b m q,
    ∃ P ∈ parts (left T.1 T.2) b (colors k q),
      (∀ i ∈ Ico 1 b, multiplicity P i = f i) ∧
      Witness.Shape P (b-1) (slack b) ∧ Witness.Profile P (b-1) upper ∧
      w/2 ≤ log ((batch G b m q).card:ℝ) + log (Witness.expectedPartitions (b-1) P)

theorem prepare (h : Dimensions n b k q) (hw : LargeType G b m k w q)
    (hr : roomy b (colors k q))
    (hc : ((count b G:ℝ)+count (b+1) G) * exp (-0.14*b) ≤ 0.0002*n)
    (hd : Removal n b k q.1 q.2 (sites n b q) (colors k q))
    (hl : 2*log k + b*penalty b (colors k q) ≤ w/2) (hp : 0 ≤ w)
    (hs : ScaleFits b (sites n b q))
    (ha : Parameters n b (sites n b q) (removedGap b (sites n b q) (colors k q)) upper)
    (hn : (n:ℝ) ≤ 2^b) (hk : 200*(b:ℝ)^2 ≤ colors k q) :
    Prepared G b m k q w upper := by
  obtain ⟨f,hf,hT⟩ := templates h hr G m
  obtain ⟨hm,he⟩ := profile_margin h hw hr hf hc hd hl hp
  have hj : colors k q ≤ n := by
    have ht := hd.budget.low
    have hb : (50:ℝ) ≤ b := by exact_mod_cast h.big
    have hx : k ≤ n := by
      exact_mod_cast (show (k:ℝ) ≤ n by nlinarith only [ht,hb,hd.budget.pos])
    have := h.fit
    omega
  refine ⟨f,hf,hr,?_⟩
  intro T ht
  obtain ⟨P,hP,hF⟩ := hT T ht
  have hv := sizes_of_batch ht
  have hf' : Shape b (left T.1 T.2).card (colors k q) (saddle n b k q) f := hv.symm ▸ hf
  have hw' := block_shape hP h.big hj hn h.upper hf' hF
  refine ⟨P,hP,hF,hw',?_,?_⟩
  · refine assemble (by rw [hv];exact hs) (by rw [hv];exact ha) h.positive
      (by rw [hv];exact h.nonempty) (by rw [hv];exact h.optimum) hf' hk
      (by rw [hv];exact hm) hP hF hw'
  have hb := h.big
  cases b with
  | zero => omega
  | succ c =>
    rw [Nat.succ_sub_one,exact_mass hP hF,hv]
    exact he

#print axioms prepare
end Response.Zigzag.Replica.Profile
