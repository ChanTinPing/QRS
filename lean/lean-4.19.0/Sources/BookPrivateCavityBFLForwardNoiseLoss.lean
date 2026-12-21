module

public import BookPrivateCavityBFLForwardNoiseMGF
public import BookPrivateCavityBFLForwardNoiseAll
@[expose] public section

namespace JSP960.BookPrivateCavity
open JSP960.RemovalTerminalLaw JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
open scoped BigOperators

noncomputable def bflNoiseLoss (s : LadderState) (hs : LadderGood s) {N : ℕ}
    (a b : Fin N) (g : Graph) (u : Offer) : ℝ :=
  rootedExtLoss (bflEmbeddingRoster s hs.1 N a b) (bflTestEdges s) g u

set_option maxHeartbeats 1800000 in
/-- Actual one-step normalized count loss.  The symbol A is the local
pin penalty N^ε/(N p²), not a worst-cut replacement. The scale S' is
the next-window scale, so multiplication by the moving barrier is exact. -/
theorem bflNoise_real_scaled_loss (s : LadderState) (hs : LadderGood s)
    (hRoot : ∀ e∈s.edges,1<e.2) {N : ℕ} (a b : Fin N)
    (T : Finset Offer) (g : Graph) (hnd : g.Nodup)
    (hO : (ordinaryChoices T g ∅).Nonempty)
    (m D δ S S' ζ A : ℝ) (hm : 0<m) (hD : 0<D)
    (hδ : 0≤δ) (hδ1 : δ≤1/2) (hM : (g.toFinset.card:ℝ)=m)
    (hRows : ∀ e∈g,(1-δ)*D≤((trackingWedges T g e).card:ℝ) ∧
      ((trackingWedges T g e).card:ℝ)≤(1+δ)*D)
    (hS : 0<S) (hS' : S/2≤S') (hζ : 0<ζ) (hA : 0<A)
    (hW : (bflRootedCopies s hs.1 N a b g:ℝ)≤2*S)
    (hPin : ∀ (pin : Fin (s.last+1)) (tip : Fin N),1<pin.val →
      rootedExtCount (bflNoisePinRoster s hs a b pin tip) (bflTestEdges s) g≤A*S) :
    let O := ordinaryChoices T g ∅;
    let X (u : Offer) := bflNoiseLoss s hs a b g u/(ζ*S');
    let J := 6*((s.last+1:ℕ):ℝ)*A/ζ;
    let V := 216*((s.last+1:ℕ):ℝ)*(s.edges.card:ℝ)*A/(m*ζ^2);
    (∀ u∈O, 0≤X u ∧ X u≤J) ∧
      J*((∑ u∈O,X u)/(O.card:ℝ))≤V := by
  classical
  let O := ordinaryChoices T g ∅
  let Q := (O.card:ℝ)
  let F := bflEmbeddingRoster s hs.1 N a b
  let I := bflTestEdges s (N:=N)
  let W := (bflRootedCopies s hs.1 N a b g:ℝ)
  let d := rootedExtLossMean F I T ∅ g
  let J := 6*((s.last+1:ℕ):ℝ)*A/ζ
  let V := 216*((s.last+1:ℕ):ℝ)*(s.edges.card:ℝ)*A/(m*ζ^2)
  let X (u : Offer) := bflNoiseLoss s hs a b g u/(ζ*S')
  have hQ : 0<Q := by
    change (0:ℝ)<(O.card:ℝ)
    exact_mod_cast Finset.card_pos.mpr hO
  have hS'0 : 0<S' := by linarith only [hS,hS']
  have hW0 : 0≤W := Nat.cast_nonneg _
  have hD0 : 0≤D := hD.le
  have hq := (actual_side_Q_corridor T g m D δ hm hD hδ hδ1 hM hRows).1
  have hCard : ∀ f∈liveRootedExtensions F I g,(I f).card=s.edges.card := by
    intro f hf
    have hF := (Finset.mem_filter.mp hf).1
    exact bflTestEdges_card s f hs (Finset.mem_filter.mp hF).2.1
  have hRows' : ∀ e∈g.toFinset,
      D-δ*D≤((trackingWedges T g e).card:ℝ) ∧
      ((trackingWedges T g e).card:ℝ)≤D+δ*D := by
    intro e he
    obtain ⟨hL,hU⟩ := hRows e (List.mem_toFinset.mp he)
    constructor <;> linarith only [hL,hU]
  have hMean := (rootedExtLossMean_corridor _ F I T g hnd s.edges.card hCard D (δ*D) hRows').2
  change d≤W*(s.edges.card:ℝ)*(D+δ*D)/Q at hMean
  have hMedian : d≤9*(s.edges.card:ℝ)*W/m := by
    refine hMean.trans ((div_le_iff₀ hQ).mpr ?_)
    have h1 := mul_le_mul_of_nonneg_left hδ1 hD0
    have h2 : W*(s.edges.card:ℝ)*(D+δ*D)≤W*(s.edges.card:ℝ)*(3*D/2) :=
      mul_le_mul_of_nonneg_left (by linarith only [h1]) (by positivity)
    have h3 : (9*(s.edges.card:ℝ)*W/m)*(m*D/6)≤(9*(s.edges.card:ℝ)*W/m)*Q :=
      mul_le_mul_of_nonneg_left hq (by positivity)
    refine h2.trans (?_ : _≤_)
    convert h3 using 1
    field_simp
    ring
  refine ⟨?_,?_⟩
  · intro u _
    have H := bflNoise_actual_deletion_jump s hs hRoot a b g hnd u (A*S) (by positivity)
      (fun pin tip hp _ => hPin pin tip hp)
    change 0≤X u ∧ X u≤J
    refine ⟨div_nonneg H.1 (by positivity), (div_le_iff₀ (show 0<ζ*S' by positivity)).mpr ?_⟩
    refine H.2.trans ?_
    have hA0 : 0≤A := hA.le
    have hDim : ((s.last-1:ℕ):ℝ)≤((s.last+1:ℕ):ℝ) := by exact_mod_cast (show s.last-1≤s.last+1 by omega)
    have hX := mul_le_mul_of_nonneg_right hDim (show 0≤3*(A*S) by positivity)
    have hY := mul_le_mul_of_nonneg_left hS' (show 0≤6*((s.last+1:ℕ):ℝ)*A by positivity)
    rw [show J*(ζ*S')=6*((s.last+1:ℕ):ℝ)*A*S' by unfold J; field_simp]
    linarith only [hX,hY]
  · have hAvg : (∑ u∈O,X u)/(O.card:ℝ)=d/(ζ*S') := by
      unfold X d rootedExtLossMean
      rw [← Finset.sum_div,div_div,div_div,mul_comm (ζ*S')]
      rfl
    change J*((∑ u∈O,X u)/(O.card:ℝ))≤V
    rw [hAvg]
    have hD : d/(ζ*S')≤36*(s.edges.card:ℝ)/(m*ζ) := by
      apply (div_le_iff₀ (show 0<ζ*S' by positivity)).mpr
      have hW' : W≤2*S := hW
      have h1 := mul_le_mul_of_nonneg_left hW'
        (show 0≤9*(s.edges.card:ℝ)/m by positivity)
      have h2 := mul_le_mul_of_nonneg_left hS'
        (show 0≤36*(s.edges.card:ℝ)/m by positivity)
      refine hMedian.trans ?_
      rw [show 36*(s.edges.card:ℝ)/(m*ζ)*(ζ*S')=36*(s.edges.card:ℝ)*S'/m by field_simp]
      ring_nf at h1 h2 ⊢
      linarith only [h1,h2]
    refine (mul_le_mul_of_nonneg_left hD (by positivity : 0≤J)).trans_eq ?_
    unfold J V
    field_simp
    ring

end JSP960.BookPrivateCavity

