module

public import ZigzagLowMomentCutoff
@[expose] public section

/-! Constant-field lower product pairs on the same residue. The
overlap in properness and the common top classes remain explicit. -/
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue

theorem lowSamePairMean {x b k : ℕ} (P Q : Finset (Block x))
    (hf : (internal P).card = (internal Q).card) :
    finiteMean (fun G => (lowMarkedTerm (b:=b) (k:=k) P 1).weight (fun U => inside U.val) G*
      (lowMarkedTerm (b:=b) (k:=k) Q 1).weight (fun U => inside U.val) G) =
      exp (2*topTilt x k b*expected x b)*
        taggedGraphMass (internal P ∪ internal Q) (fun _ => lowSingleField x k b (internal P).card 2)
          univ (fun _ : Label x b => 2*topTilt x k b) := by
  simp_rw [MarkedTerm.weight_mul]
  unfold lowMarkedTerm MarkedTerm.pair MarkedTerm.weight finiteMean taggedGraphMass
  dsimp only
  rw [← hf]
  have F : lowSingleField x k b (internal P).card 1+lowSingleField x k b (internal P).card 1 =
      lowSingleField x k b (internal P).card 2 := by unfold lowSingleField; ring
  simp_rw [F]
  have H : 1*topTilt x k b+1*topTilt x k b = 2*topTilt x k b := by ring
  simp_rw [H]
  simp only [sum_const,nsmul_eq_mul]
  rw [← mul_sum]
  have e : 1*topTilt x k b*expected x b-((ER.pairs x).card:ℝ)*lowSingleField x k b (internal P).card 1/2+
      (1*topTilt x k b*expected x b-((ER.pairs x).card:ℝ)*lowSingleField x k b (internal P).card 1/2) =
      2*topTilt x k b*expected x b+(-(((ER.pairs x).card:ℝ)*lowSingleField x k b (internal P).card 2)/2) := by
    unfold lowSingleField
    ring
  rw [e,exp_add]
  ring

set_option maxHeartbeats 950000 in
theorem lowSamePair_effective {x b k f : ℕ} (P Q : Finset (Block x)) (hb : 2 ≤ b) (hx : b ≤ x)
    (pd : (P : Set (Block x)).PairwiseDisjoint id) (qd : (Q : Set (Block x)).PairwiseDisjoint id)
    (pc : ∀ D ∈ P, D.card ≤ b) (qc : ∀ D ∈ Q, D.card ≤ b)
    (pf : (internal P).card = f) (qf : (internal Q).card = f)
    (pk : (topBlocks P b).card = k) (qk : (topBlocks Q b).card = k) :
    let R := internal P ∪ internal Q
    let g := (internal P ∩ internal Q).card
    let j := (topBlocks P b ∩ topBlocks Q b).card
    let β := topTilt x k b
    let N := ((ER.pairs x).card:ℝ)
    let T := 2*(f:ℝ)/N
    let θ := lowSingleField x k b f 2
    let W := lowSingleContact x k b 2
    let J := (1-exp (-(2*β)))*expected x b
    taggedEffectiveExponent R (fun _ => θ) (fun _ : Label x b => 2*β)+2*β*expected x b =
      -(R.card:ℝ)*log 2-2*((f:ℝ)^2/N)+T*g-2*β*(2*k-j)-J+2*β*expected x b+
        (g:ℝ)*W+N*W^2/2 := by
  intro R g j β N T θ W J
  let z (_ : Label x b) := 1-exp (-(2*β))
  have iz : fairIntensity z = J := fairIntensity_const x b _
  have jz : ∀ e ∈ ER.pairs x, fairEdgeIntensity z e = J*(b.choose 2:ℝ)/N := fun _ he =>
    fairEdgeIntensity_const hb hx _ he
  have z₁ (e : Fin x × Fin x) (he : e ∈ ER.pairs x) : θ/2+fairEdgeIntensity z e = T+W := by
    rw [jz e he]
    unfold θ T W lowSingleField lowSingleContact N J β
    ring
  have z₂ (e : Fin x × Fin x) (he : e ∈ ER.pairs x) :
      (θ+2*fairEdgeIntensity z e)^2 = (2*(T+W))^2 := by
    rw [show θ+2*fairEdgeIntensity z e = 2*(T+W) by linarith only [z₁ e he]]
  have Rn : (R.card:ℝ) = 2*(f:ℝ)-g := by
    have h := card_union_add_card_inter (internal P) (internal Q)
    rw [pf,qf] at h
    have h' : (R.card:ℝ)+(g:ℝ) = (f:ℝ)+(f:ℝ) := by exact_mod_cast h
    linarith
  have F : ((forcedTags R (univ : Finset (Label x b)) (fun U => inside U.val)).card:ℝ) = 2*(k:ℝ)-j := by
    have e := forcedTags_pair pd qd pc qc hb
    rw [filter_union] at e
    change (forcedTags R (univ : Finset (Label x b)) (fun U => inside U.val)).image Subtype.val =
      topBlocks P b ∪ topBlocks Q b at e
    rw [← card_image_of_injective _ Subtype.val_injective,e]
    have h := card_union_add_card_inter (topBlocks P b) (topBlocks Q b)
    rw [pk,qk] at h
    have h' : ((topBlocks P b ∪ topBlocks Q b).card:ℝ)+(j:ℝ) = (k:ℝ)+(k:ℝ) := by exact_mod_cast h
    linarith
  have xp : 0 < (x:ℝ) := by exact_mod_cast (show 0 < x by omega)
  have np : 0 < N := (by positivity : 0 < (x:ℝ)^2/4).trans_le (pair_count_lower (hb.trans hx))
  unfold taggedEffectiveExponent
  change -(R.card:ℝ)*log 2-(∑ U ∈ forcedTags R (univ : Finset (Label x b)) (fun U => inside U.val), 2*β)-
    fairIntensity z-(∑ e ∈ R, (θ/2+fairEdgeIntensity z e))+
      (∑ e ∈ ER.pairs x, (θ+2*fairEdgeIntensity z e)^2)/8+2*β*expected x b = _
  rw [iz,sum_congr rfl (fun e he => z₁ e (union_subset (internal_legal P) (internal_legal Q) he)),sum_congr rfl z₂]
  simp only [sum_const,nsmul_eq_mul,F,Rn]
  rw [show ((internal P ∪ internal Q).card:ℝ) = 2*(f:ℝ)-g from Rn]
  rw [show ((ER.pairs x).card:ℝ) = N from rfl]
  unfold T
  field_simp [np.ne']
  ring

theorem lowSamePair_compare {x b k f : ℕ} (P Q : Finset (Block x)) (hb : 2 ≤ b) (hx : b ≤ x) (hk : 0 < k)
    (pd : (P : Set (Block x)).PairwiseDisjoint id) (qd : (Q : Set (Block x)).PairwiseDisjoint id)
    (pc : ∀ D ∈ P, D.card ≤ b) (qc : ∀ D ∈ Q, D.card ≤ b)
    (pf : (internal P).card = f) (qf : (internal Q).card = f)
    (pk : (topBlocks P b).card = k) (qk : (topBlocks Q b).card = k) :
    let R := internal P ∪ internal Q
    let g := (internal P ∩ internal Q).card
    let j := (topBlocks P b ∩ topBlocks Q b).card
    let β := topTilt x k b
    let N := ((ER.pairs x).card:ℝ)
    let T := 2*(f:ℝ)/N
    let θ := lowSingleField x k b f 2
    taggedEffectiveExponent R (fun _ => θ) (fun _ : Label x b => 2*β) ≤
      taggedEffectiveExponent (internal P) (fun _ => θ) (fun _ : Label x b => 2*β) -
        ((f:ℝ)-g)*log 2-2*((f:ℝ)^2/N)+T*g-2*β*((k:ℝ)-j)+(f:ℝ)*|lowSingleContact x k b 2| := by
  intro R g j β N T θ
  let W := lowSingleContact x k b 2
  have wn : W ≤ 0 := by
    let μ := expected x b
    have a : 1-exp (-(2*β)) ≤ 2*β := by linarith only [add_one_le_exp (-(2*β))]
    have μn : 0 ≤ μ := by unfold μ expected; positivity
    have e := mul_le_mul_of_nonneg_right a μn
    have b := topTilt_mul_expected hk hx
    change β*μ = (k:ℝ) at b
    have q : (1-exp (-(2*β)))*μ-2*(k:ℝ) ≤ 0 := by linarith only [e,b]
    unfold W lowSingleContact
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg q (Nat.cast_nonneg _)) (by positivity)
  have Rn : (R.card:ℝ) = 2*(f:ℝ)-g := by
    have h := card_union_add_card_inter (internal P) (internal Q)
    rw [pf,qf] at h
    have h' : (R.card:ℝ)+(g:ℝ) = (f:ℝ)+(f:ℝ) := by exact_mod_cast h
    linarith
  have e₁ := lowSamePair_effective P Q hb hx pd qd pc qc pf qf pk qk
  have e₂ := lowSingleEffectiveExponent P 2 hb hx pd pc pk
  simp only [pf] at e₂
  change taggedEffectiveExponent R (fun _ => θ) (fun _ : Label x b => 2*β)+2*β*expected x b = _ at e₁
  change taggedEffectiveExponent (internal P) (fun _ => θ) (fun _ : Label x b => 2*β)+2*β*expected x b = _ at e₂
  simp only [show (2:ℝ)^2/2-2 = 0 by norm_num,zero_mul,add_zero,show (2:ℝ)-1=1 by norm_num,one_mul] at e₂
  have w := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (g:ℝ) by positivity) wn
  change _ ≤ _
  change _ = -(R.card:ℝ)*log 2-2*((f:ℝ)^2/N)+T*g-2*β*(2*k-j)-
    (1-exp (-(2*β)))*expected x b+2*β*expected x b+(g:ℝ)*W+N*W^2/2 at e₁
  change _ = -(f:ℝ)*log 2-2*β*k-(1-exp (-(2*β)))*expected x b+2*β*expected x b+
    (f:ℝ)*W+N*W^2/2 at e₂
  rw [Rn] at e₁
  rw [show |lowSingleContact x k b 2| = -W from abs_of_nonpos wn]
  nlinarith only [e₁,e₂,w]

end Response.Zigzag.Replica.FibreRepair
