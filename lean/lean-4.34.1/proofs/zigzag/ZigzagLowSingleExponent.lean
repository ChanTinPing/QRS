module

public import ZigzagHighRelativeSparse
@[expose] public section

/-! The exact lower single exponent for a constant private tag field,
with the residual centered edge term retained explicitly. -/
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue

theorem fairIntensity_const (x b : ℕ) (z : ℝ) :
    fairIntensity (fun _ : Label x b => z) = z*expected x b := by
  unfold fairIntensity fairTagged expected
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_coe,card_powersetCard,card_univ,Fintype.card_fin]
  ring

theorem fairEdgeIntensity_const {x b : ℕ} (hb : 2 ≤ b) (hxb : b ≤ x) (z : ℝ)
    {e : Fin x × Fin x} (he : e ∈ ER.pairs x) :
    fairEdgeIntensity (fun _ : Label x b => z) e =
      z*expected x b*(b.choose 2:ℝ)/(ER.pairs x).card := by
  unfold fairEdgeIntensity fairTagged
  rw [sum_const,nsmul_eq_mul]
  change ((labelsAtEdge e b).card:ℝ)*(z/(2:ℝ)^(b.choose 2)) = _
  rw [labelsAtEdge_card e he hb]
  have a := incident_choose_ratio hb hxb
  have cn : (x.choose b:ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hxb).ne'
  have x0 : (x:ℝ) ≠ 0 := by exact_mod_cast (show x ≠ 0 by omega)
  have x1 : (x:ℝ)-1 ≠ 0 := by exact sub_ne_zero.mpr (by exact_mod_cast (show x ≠ 1 by omega))
  have E : ((ER.pairs x).card:ℝ) = (x:ℝ)*((x:ℝ)-1)/2 := by
    have e := congrArg (fun n : ℕ => (n:ℝ)) (ER.Fixed.pairs_size x)
    push_cast [Nat.cast_sub (show 1 ≤ x by omega)] at e
    linarith
  unfold expected
  rw [Nat.cast_choose_two,E]
  have eq : (((x-2).choose (b-2):ℕ):ℝ) = (x.choose b:ℝ)*((b:ℝ)*(b-1)/((x:ℝ)*(x-1))) := by
    rw [← a, mul_div_cancel₀ _ cn]
  rw [eq]
  field_simp [x0,x1]

def lowSingleField (x k b f : ℕ) (v : ℝ) : ℝ :=
  v*(2*(f:ℝ)/(ER.pairs x).card-2*(k:ℝ)*(b.choose 2:ℝ)/(ER.pairs x).card)

def lowSingleGraphMass {x k b : ℕ} (P : Finset (Block x)) (v : ℝ) : ℝ :=
  let β := topTilt x k b
  exp (v*β*expected x b)*taggedGraphMass (internal P)
    (fun _ => lowSingleField x k b (internal P).card v) univ (fun _ : Label x b => v*β)

def lowSingleContact (x k b : ℕ) (v : ℝ) : ℝ :=
  let β := topTilt x k b
  let J := (1-exp (-(v*β)))*expected x b
  (J-v*k)*(b.choose 2:ℝ)/(ER.pairs x).card

set_option maxHeartbeats 950000 in
theorem lowSingleEffectiveExponent {x b k : ℕ} (P : Finset (Block x)) (v : ℝ) (hb : 2 ≤ b) (hx : b ≤ x)
    (pd : (P : Set (Block x)).PairwiseDisjoint id) (pc : ∀ D ∈ P, D.card ≤ b)
    (top : (topBlocks P b).card = k) :
    let f := (internal P).card
    let θ := lowSingleField x k b f v
    let β := topTilt x k b
    let J := (1-exp (-(v*β)))*expected x b
    let W := lowSingleContact x k b v
    taggedEffectiveExponent (internal P) (fun _ => θ) (fun _ : Label x b => v*β)+v*β*expected x b =
      -(f:ℝ)*log 2+(v^2/2-v)*((f:ℝ)^2/(ER.pairs x).card)-v*β*k-J+v*β*expected x b+
        (v-1)*f*W+((ER.pairs x).card:ℝ)*W^2/2 := by
  intro f θ β J W
  let N := ((ER.pairs x).card:ℝ)
  have xp : 0 < (x:ℝ) := by exact_mod_cast (show 0 < x by omega)
  have np : 0 < N := (by positivity : 0 < (x:ℝ)^2/4).trans_le (pair_count_lower (hb.trans hx))
  let z (U : Label x b) := 1-exp (-(v*β))
  have iz : fairIntensity z = J := fairIntensity_const x b _
  have jz : ∀ e ∈ ER.pairs x, fairEdgeIntensity z e = J*(b.choose 2:ℝ)/N := fun _ he =>
    fairEdgeIntensity_const hb hx _ he
  have z₁ (e : Fin x × Fin x) (he : e ∈ ER.pairs x) :
      θ/2+fairEdgeIntensity z e = v*f/N+W := by
    rw [jz e he]
    unfold θ W lowSingleField lowSingleContact N J β
    ring
  have z₂ (e : Fin x × Fin x) (he : e ∈ ER.pairs x) :
      (θ+2*fairEdgeIntensity z e)^2 = (2*(v*f/N+W))^2 := by
    have q := z₁ e he
    rw [show θ+2*fairEdgeIntensity z e = 2*(v*f/N+W) by linarith only [q]]
  have ftop : (forcedTags (internal P) (univ : Finset (Label x b)) (fun U => inside U.val)).card = k := by
    have e := forcedTags_pair pd (show (↑(∅ : Finset (Block x)) : Set (Block x)).PairwiseDisjoint id by simp)
      pc (by simp) hb
    have q : (forcedTags (internal P) (univ : Finset (Label x b)) (fun U => inside U.val)).image Subtype.val = topBlocks P b := by
      simpa only [internal,biUnion_empty,union_empty,topBlocks] using e
    rw [← top,← q,card_image_of_injective _ Subtype.val_injective]
  unfold taggedEffectiveExponent
  change (-(f:ℝ))*log 2-(∑ U ∈ forcedTags (internal P) (univ : Finset (Label x b)) (fun U => inside U.val), v*β)-
    fairIntensity z-(∑ e ∈ internal P, (θ/2+fairEdgeIntensity z e))+
      (∑ e ∈ ER.pairs x, (θ+2*fairEdgeIntensity z e)^2)/8+v*β*expected x b = _
  rw [iz,sum_congr rfl (fun e he => z₁ e (internal_legal P he)),sum_congr rfl z₂]
  simp only [sum_const,nsmul_eq_mul,ftop]
  change -(f:ℝ)*log 2 - (k:ℝ)*(v*β)-J-(f:ℝ)*(v*f/N+W)+N*(2*(v*f/N+W))^2/8+v*β*expected x b = _
  have eq : (v^2/2-v)*((f:ℝ)^2/(ER.pairs x).card)= (v^2/2-v)*((f:ℝ)^2/N) := rfl
  rw [eq]
  field_simp [np.ne']
  ring

end Response.Zigzag.Replica.FibreRepair
