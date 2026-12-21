module

public import BookPrivateCavityBFLForwardSideSubNormalized
public import BookPrivateCavityBFLForwardSideNumericStep
public import RemovalTerminalLawEarlyTrackingBootstrap
@[expose] public section

namespace JSP960.BookPrivateCavity
open JSP960.RemovalTerminalLaw JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped BigOperators
noncomputable local instance : DecidableEq Offer := Classical.decEq _

private theorem actual_ordinary_eq_live (T : Finset Offer) (g : Graph) :
    ordinaryChoices T g ∅=liveProposals T g := by
  classical
  ext e
  simp [ordinaryChoices,liveProposals,touches]

theorem actual_side_Q_corridor (T : Finset Offer) (g : Graph)
    (m D eps : ℝ) (hm : 0<m) (hD : 0<D) (_heps : 0≤eps) (heps' : eps≤1/2)
    (hM : (g.toFinset.card:ℝ)=m)
    (hC : ∀ e∈g, (1-eps)*D≤((trackingWedges T g e).card:ℝ) ∧
      ((trackingWedges T g e).card:ℝ)≤(1+eps)*D) :
    let Q := ((ordinaryChoices T g ∅).card:ℝ);
    m*D/6≤Q ∧
    ∀ e∈g.toFinset, |((trackingWedges T g e).card:ℝ)-3*Q/m|≤2*eps*D := by
  rw [actual_ordinary_eq_live]
  let Q := ((liveProposals T g).card:ℝ)
  have hSum := liveProposals_card_via_codegrees T g
  have hL : m*((1-eps)*D)≤3*Q := by
    rw [← hSum,← hM]
    rw [show ((g.toFinset.card:ℝ)*((1-eps)*D)) = ∑ _ ∈ g.toFinset,(1-eps)*D by simp]
    exact Finset.sum_le_sum (fun e he => (hC e (List.mem_toFinset.mp he)).1)
  have hU : 3*Q≤m*((1+eps)*D) := by
    rw [← hSum,← hM]
    rw [show ((g.toFinset.card:ℝ)*((1+eps)*D)) = ∑ _ ∈ g.toFinset,(1+eps)*D by simp]
    exact Finset.sum_le_sum (fun e he => (hC e (List.mem_toFinset.mp he)).2)
  have hmeanL : (1-eps)*D≤3*Q/m := (le_div_iff₀ hm).mpr (by simpa only [mul_comm m] using hL)
  have hmeanU : 3*Q/m≤(1+eps)*D := (div_le_iff₀ hm).mpr (by simpa only [mul_comm m] using hU)
  refine ⟨?_,?_⟩
  · have hb := mul_le_mul_of_nonneg_right heps' (show 0≤m*D by positivity)
    nlinarith only [hL,hb]
  · intro e he
    have hc := hC e (List.mem_toFinset.mp he)
    exact abs_le.mpr ⟨by linarith only [hc.1,hmeanU],by linarith only [hc.2,hmeanL]⟩

set_option maxHeartbeats 1200000 in
theorem side_actual_normalized_harmonic_tail {j N : ℕ}
    (F : ForwardSideFan j) (root : ℕ→Fin N) (A : Finset (Fin (j+1)→Fin N))
    (hA : A⊆sideCoreRoster F root)
    (T : Finset Offer) (stop : TrackingState→Prop)
    (n : ℕ) (s : TrackingState) (m₀ κ eps xi Dmin θ σ a : ℝ) (scale : ℕ→ℝ)
    (h0 : s.index=0) (hθ : 0≤θ) (hσ : |σ|=1)
    (hm : 3<m₀-3*(n:ℝ)) (hmLarge : 6*(F.edges.card:ℝ)≤m₀-3*(n:ℝ))
    (hκ : 0<κ) (hD : 0<Dmin) (hDmin : Dmin≤κ*(m₀-3*(n:ℝ))^2)
    (hE : 0≤eps) (hE1 : eps≤1/2) (hXi : 0≤xi)
    (hS : ∀ i,0<scale i) (hSmin : ∀ i≤n,1≤xi*scale i)
    (hScale : ∀ i<n,
      scale (i+1)=scale i*(1-3/(m₀-3*(i:ℝ)))^F.edges.card)
    (hθsmall : θ*(3*((j+1:ℕ):ℝ)+1)*xi≤1/2)
    (hg : ∀ z,¬stop z → z.index<n →
      σ*rootedExtCount A (sideImageTests F root) z.graph/scale z.index<a →
      (ordinaryChoices T z.graph ∅).Nonempty →
      z.graph.Nodup ∧ (z.graph.toFinset.card:ℝ)=m₀-3*(z.index:ℝ) ∧
      rootedExtCount A (sideImageTests F root) z.graph≤2*scale z.index ∧
      (∀ e∈z.graph,
        (1-eps)*(κ*(m₀-3*(z.index:ℝ))^2)≤((trackingWedges T z.graph e).card:ℝ) ∧
        ((trackingWedges T z.graph e).card:ℝ)≤(1+eps)*(κ*(m₀-3*(z.index:ℝ))^2)) ∧
      (∀ (pin : Fin (j+1)) (tip : Fin N),
        rootedExtCount (sidePinnedRoster F root pin tip) (sideImageTests F root) z.graph≤
          xi*scale z.index)) :
    let mMin := m₀-3*(n:ℝ);
    let q := F.edges.card;
    let B₀ := 48*(q:ℝ)*eps+24*(q:ℝ)^2/Dmin+36*(q:ℝ)^2/mMin;
    let V₀ := 72*(q:ℝ)*(3*((j+1:ℕ):ℝ)+1)*xi;
    let score (z : TrackingState) := σ*rootedExtCount A (sideImageTests F root) z.graph/scale z.index;
    trackingHit T ∅ (fun z => stop z ∨ n≤z.index)
      (fun z => z.index≤n ∧ a≤score z) n s ≤
      Real.exp (-θ*(a-score s)+(θ*B₀+θ^2*V₀)*(Real.log m₀-Real.log mMin)/3) := by
  let m (i : ℕ) := m₀-3*((min i n:ℕ):ℝ)
  let mMin := m₀-3*(n:ℝ)
  let q := F.edges.card
  let v := j+1
  let B₀ := 48*(q:ℝ)*eps+24*(q:ℝ)^2/Dmin+36*(q:ℝ)^2/mMin
  let V₀ := 72*(q:ℝ)*(3*(v:ℝ)+1)*xi
  let D i := κ*(m i)^2
  let K (i : ℕ) := 2*scale i
  let L (i : ℕ) := m i*D i/6
  let R (i : ℕ) := 2*eps*D i
  let P (i : ℕ) := xi*scale i
  let J i := 3*(v:ℝ)*(P i)+1
  let mean i := 3*(q:ℝ)*K i/m i+K i*(q:ℝ)*(R i)/L i
  let bias i := (K i*((q:ℝ)*(R i)+(q.choose 2:ℝ))/L i+
    K i*(q.choose 2:ℝ)*(3/m i)^2)/scale (i+1)
  have hmge (i) : mMin≤m i := by
    have h := (show ((min i n:ℕ):ℝ)≤(n:ℝ) from by exact_mod_cast min_le_right i n)
    unfold m mMin
    linarith only [h]
  have hMin : 0<mMin := (show (0:ℝ)<3 by norm_num).trans hm
  have hmp (i) : 0<m i := hMin.trans_le (hmge i)
  have hm3 (i) : 3<m i := hm.trans_le (hmge i)
  have hEq (i) (hi : i≤n) : m i=m₀-3*(i:ℝ) := by unfold m; rw [min_eq_left hi]
  have hDp (i) : 0<D i := mul_pos hκ (sq_pos_of_pos (hmp i))
  have hDge (i) : Dmin≤D i := hDmin.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hMin.le (hmge i) 2) hκ.le)
  have hScale' (i) (hi : i<n) :
      scale (i+1)=scale i*(1-3/m i)^q := by simpa only [hEq i hi.le,q] using hScale i hi
  have hRatio (i) (hi : i<n) : scale i/2≤scale (i+1) := by
    rw [hScale' i hi]
    have hh : 6*(q:ℝ)≤m i := hmLarge.trans (hmge i)
    have hSmall : (q:ℝ)*(3/m i) ≤ 1/2 := by
      rw [← mul_div_assoc]
      apply (div_le_iff₀ (hmp i)).mpr
      calc
        (q:ℝ)*3 = (1/2)*(6*(q:ℝ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hh (by norm_num)
    have hN : (-2:ℝ)≤ -(3/m i) := by
      have hh := (div_le_iff₀ (hmp i)).mpr (show (3:ℝ)≤1*m i by simpa using (hm3 i).le)
      linarith only [hh]
    have hPow := one_add_mul_le_pow hN q
    rw [show (1:ℝ)+ -(3/m i)=1-3/m i by ring] at hPow
    have hh' := mul_le_mul_of_nonneg_left (show (1/2:ℝ)≤(1-3/m i)^q by
      linarith only [hPow,hSmall]) (hS i).le
    linarith only [hh']
  have hStep (i) (hi : i<n) :=
    bfl_side_step_numeric (hmp i) (hDp i) (hS i) (hRatio i hi)
      hE hE1 hXi (hSmin i hi.le) q v
  have hSmall (i) (hi : i<n) : θ*J i≤scale (i+1) := by
    have h1 := mul_le_mul_of_nonneg_left (hStep i hi).2.2 hθ
    have h2 := mul_le_mul_of_nonneg_right hθsmall (hS i).le
    have h3 := hRatio i hi
    change θ*J i≤θ*((3*(v:ℝ)+1)*xi*scale i) at h1
    change θ*(3*(v:ℝ)+1)*xi*scale i≤(1/2)*scale i at h2
    calc
      θ*J i ≤ θ*((3*(v:ℝ)+1)*xi*scale i) := h1
      _ = θ*(3*(v:ℝ)+1)*xi*scale i := by ring
      _ ≤ (1/2)*scale i := h2
      _ = scale i/2 := by ring
      _ ≤ _ := h3
  have hCore := bflSide_subroster_normalized_hit_of_physical_caps F root A hA T stop
    m scale K L R P θ σ a n s h0 hθ hσ hm3 hS hScale'
    (fun i => mul_nonneg (by norm_num) (hS i).le)
    (fun i => div_pos (mul_pos (hmp i) (hDp i)) (by norm_num))
    (fun i => mul_nonneg (mul_nonneg (by norm_num) hE) (hDp i).le)
    (fun i => mul_nonneg hXi (hS i).le)
    (fun i hi => by simpa only [J,v,Nat.cast_add,Nat.cast_one] using hSmall i hi)
    (by
      intro z hz hi ht ha
      obtain ⟨hn,hM,hK,hG,hPin⟩ := hg z hz hi ht ha
      have hM' := hEq z.index hi.le
      have hQ := actual_side_Q_corridor T z.graph (m z.index) (D z.index) eps
        (hmp _) (hDp _) hE hE1 (hM.trans hM'.symm) (by simpa only [D,hM'] using hG)
      exact ⟨hn,hK,hQ.1,hQ.2,hPin⟩)
  refine hCore.trans (Real.exp_le_exp.mpr ?_)
  apply add_le_add_right
  have hBudget (i : ℕ) (hi : i∈Finset.range n) :
    θ*bias i+θ^2*J i*mean i/(scale (i+1))^2 ≤ (θ*B₀+θ^2*V₀)/m i := by
    obtain ⟨hB,hV,_⟩ := hStep i (Finset.mem_range.mp hi)
    have hBi : bias i≤B₀/m i := by
      apply hB.trans
      have hDb := div_le_div_of_nonneg_left (show 0≤24*(q:ℝ)^2 by positivity) hD (hDge i)
      have hMb := div_le_div_of_nonneg_left (show 0≤36*(q:ℝ)^2 by positivity)
        hMin (hmge i)
      rw [show 36*(q:ℝ)^2/(m i)^2 = (36*(q:ℝ)^2/m i)/m i by ring]
      unfold B₀
      rw [← add_div]
      exact div_le_div_of_nonneg_right (add_le_add (add_le_add_right hDb _) hMb) (hmp i).le
    change J i*mean i/(scale (i+1))^2≤V₀/m i at hV
    have h1 := mul_le_mul_of_nonneg_left hBi hθ
    have h2 := mul_le_mul_of_nonneg_left hV (sq_nonneg θ)
    convert add_le_add h1 h2 using 1 <;> ring
  have hBudget' := Finset.sum_le_sum hBudget
  simp only [J,v,Nat.cast_add,Nat.cast_one] at hBudget'
  refine hBudget'.trans ?_
  have hHarm := tracking_reciprocal_edge_sum m₀ n (by linarith)
  have hEqSum : (∑ i ∈ Finset.range n, (θ*B₀+θ^2*V₀)/m i) =
      ((θ*B₀+θ^2*V₀)/3)*(∑ i∈Finset.range n,3/(m₀-3*(i:ℝ))) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi => by rw [hEq i (Finset.mem_range.mp hi).le]; ring
  rw [hEqSum,show (θ*B₀+θ^2*V₀)*(Real.log m₀-Real.log mMin)/3 =
    (θ*B₀+θ^2*V₀)/3*(Real.log m₀-Real.log mMin) by ring]
  exact mul_le_mul_of_nonneg_left hHarm (by unfold B₀ V₀; positivity)

end JSP960.BookPrivateCavity

