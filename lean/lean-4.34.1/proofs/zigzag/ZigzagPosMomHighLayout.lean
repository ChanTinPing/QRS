module

public import ZigzagPosMomEvent
@[expose] public section

/-! Detecting the layout of one and two actual placements. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair
open Residue

namespace CountGate
variable {x b k : ℕ} {P Q : Finset (Block x)} {T Θ : ℝ}

structure Shape (P : Finset (Block x)) (b k : ℕ) : Prop where
  dis : (P : Set (Block x)).PairwiseDisjoint id
  cap : ∀ D ∈ P, D.card ≤ b
  top : (topBlocks P b).card = k

def zcap (x b k : ℕ) := topTilt x k b*(1+4*(b:ℝ)^2)

def fcap (x b k : ℕ) (Θ : ℝ) := 2*Θ+4*edgeCap x b (zcap x b k)

def probs (b k : ℕ) (a : Fin x → Bool × Bool) (s : Bool) := highLabelProb b (topTilt x k b) a s

def Good (b k : ℕ) (a : Fin x → Bool × Bool) (s : Bool) :=
  |fairIntensity (probs b k a s)-k| ≤ driftCap x/4

theorem tilt_nn (x k b : ℕ) : 0 ≤ topTilt x k b := by unfold topTilt topPoissonMean; positivity
theorem zcap_nn (x b k : ℕ) : 0 ≤ zcap x b k := mul_nonneg (tilt_nn ..) (by positivity)
theorem probs_bounds (hb : 2 ≤ b) (a : Fin x → Bool × Bool) (s : Bool) (i : Label x b) :
    0 ≤ probs b k a s i ∧ probs b k a s i ≤ zcap x b k := by
  have e := highTagProb_bounds (tilt_nn x k b) (by omega : 0 < b)
    (mem_powersetCard.mp i.property).2 a s
  exact ⟨(mul_nonneg (by norm_num) (tilt_nn ..)).trans e.1,e.2⟩

theorem penalties (hb : 2 ≤ b) (small : zcap x b k ≤ 1/2) (a : Fin x → Bool × Bool) (s : Bool) :
    let γ := highLabelPenalty b (topTilt x k b) a s
    probTag γ = probs b k a s ∧ ∀ i, 3/4*topTilt x k b ≤ γ i := by
  intro γ
  have h (i : Label x b) : 0 < 1-probs b k a s i := by
    linarith only [(probs_bounds (k:=k) hb a s i).2,small]
  constructor
  · funext i
    change 1-exp (- -log (1-probs b k a s i)) = _
    rw [neg_neg,exp_log (h i)]
    ring
  intro i
  have e := highTagProb_bounds (tilt_nn x k b) (by omega : 0 < b)
    (mem_powersetCard.mp i.property).2 a s
  refine e.1.trans ?_
  change probs b k a s i ≤ -log (1-probs b k a s i)
  linarith only [log_le_sub_one_of_pos (h i)]

theorem field_bound (hb : 2 ≤ b) (hx : b ≤ x) (a : Fin x → Bool × Bool) (s : Bool)
    (cap : |T| ≤ Θ) {e} (he : e ∈ ER.pairs x) :
    |highSideField T (probs b k a s) e| ≤ Θ+2*edgeCap x b (zcap x b k) := by
  apply (abs_sub ..).trans
  rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  refine add_le_add cap (mul_le_mul_of_nonneg_left (edgeCap_le ?_ (zcap_nn ..) he hb hx) (by norm_num))
  intro U
  rw [abs_of_nonneg (probs_bounds hb a s U).1]
  exact (probs_bounds hb a s U).2

theorem force_pair (hb : 2 ≤ b) (p : Shape P b k) (q : Shape Q b k) :
    forceCount b (internal P ∪ internal Q) = (topBlocks P b ∪ topBlocks Q b).card := by
  have h := congrArg Finset.card (forcedTags_pair p.dis q.dis p.cap q.cap hb)
  rw [card_image_of_injective _ Subtype.val_injective,filter_union] at h
  exact h

theorem layout_single (hb : 2 ≤ b) (hx : b ≤ x) (small : zcap x b k ≤ 1/2)
    (p : Shape P b k) (cap : |T| ≤ Θ) {a : Fin x → Bool × Bool} {s : Bool} (g : Good b k a s) :
    let m := highMarkedTerm (b:=b) k P T a s
    Layout false m.forced m.field m.tag (2*zcap x b k) (fcap x b k Θ) := by
  intro m
  have f := twoPlacements_forcing_bounds p.dis p.dis p.cap p.cap
  rw [Finset.union_self] at f
  obtain ⟨e,d⟩ := penalties hb small a s
  refine ⟨f.1,f.2.1,f.2.2,fun _ => ⟨P,p.dis,p.cap,rfl⟩,?_,?_,?_⟩
  · intro j hj
    have r := field_bound (k:=k) hb hx a s cap hj
    unfold fcap
    exact r.trans (by linarith only [r,abs_nonneg (highSideField T (probs b k a s) j)])
  · intro i
    refine ⟨(mul_nonneg (by norm_num) (tilt_nn ..)).trans (d i),?_⟩
    change probTag (highLabelPenalty b (topTilt x k b) a s) i ≤ _
    rw [e]
    linarith only [(probs_bounds (k:=k) hb a s i).2,zcap_nn x b k]
  · have r := force_pair hb p p
    rw [Finset.union_self,Finset.union_self,p.top] at r
    change |fairIntensity (probTag (highLabelPenalty b (topTilt x k b) a s)) -
      forceCount b (internal P) - (0:ℝ)| ≤ _
    rw [e,r,sub_zero]
    unfold Good at g
    linarith only [g,abs_nonneg (fairIntensity (probs b k a s)-k)]

#print axioms layout_single
end CountGate

end Response.Zigzag.Replica.FibreRepair
