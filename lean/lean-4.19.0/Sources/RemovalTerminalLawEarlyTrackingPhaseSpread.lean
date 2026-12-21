module

public import RemovalTerminalLawEarlyTrackingInducedSpread
public import RemovalTerminalLawEarlyTrackingBootstrap
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess
open scoped BigOperators

/-- Sharp accumulation of the codegree-normalized additive overlap error. -/
theorem spread_reciprocal_cube_sum (m₀ : ℝ) (n : ℕ)
    (hm : 0 < m₀-3*(n:ℝ)) :
    (∑ i ∈ Finset.range n, 3/(m₀-3*(i:ℝ))^3) ≤
      (1/2)*(1/(m₀-3*(n:ℝ))^2-1/m₀^2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let m := m₀-3*(n:ℝ)
    have hm' : 0 < m-3 := by dsimp [m];push_cast at hm; linarith
    have hp : 0 < m := by linarith
    have hii := ih hp
    have hA : 1/m ≤ 1/(m-3) := by
      exact one_div_le_one_div_of_le hm' (by linarith)
    have hB : 3/m^2 ≤ 1/(m-3)-1/m := by
      have he : 1/(m-3)-1/m = 3/((m-3)*m) := by
        field_simp [hm'.ne',hp.ne']
        ring
      rw [he]
      apply (div_le_div_iff₀ (sq_pos_of_pos hp) (mul_pos hm' hp)).mpr
      nlinarith
    have hmA : 0 ≤ 1/(m-3)-1/m := by linarith
    have hC := mul_le_mul_of_nonneg_right (show 2/m ≤ 1/(m-3)+1/m by
      rw [show 2/m = 1/m+1/m by ring]; linarith) hmA
    have hD := mul_le_mul_of_nonneg_left hB (show 0 ≤ 2/m by positivity)
    have hh : 3/m^3 ≤ (1/2)*(1/(m-3)^2-1/m^2) := by
      have he : 2/m*(3/m^2) = 2*(3/m^3) := by ring
      rw [he] at hD
      have he' : (1/(m-3)+1/m)*(1/(m-3)-1/m) =
          1/(m-3)^2-1/m^2 := by
        calc
          _ = (1/(m-3))^2-(1/m)^2 := by ring
          _ = _ := by simp
      rw [he'] at hC
      linarith
    change (∑ i ∈ Finset.range n, 3/(m₀-3*(i:ℝ))^3) ≤
      (1/2)*(1/m^2-1/m₀^2) at hii
    rw [Finset.sum_range_succ, Nat.cast_succ, show m₀-3*((n:ℝ)+1)=m-3 by dsimp [m]; ring]
    change _+3/m^3 ≤ _
    linarith

/-- Allow any deterministic phase error eta_i in the actual stopped seed
spread theorem. Only its weighted log-grid sum is charged. -/
theorem guarded_seed_spread_phase_errors (T : Finset Offer) (F : Finset Edge)
    (good : ℕ → Graph → Prop) (g : Graph) (m₀ : ℝ) (n : ℕ)
    (η : ℕ → ℝ) (hm : 0 < m₀-3*(n:ℝ)) (hη : ∀ i, 0 ≤ η i)
    (hgood : ∀ i G, good i G → G.Nodup ∧
      (G.toFinset.card:ℝ)=m₀-3*(i:ℝ) ∧ G.toFinset.Nonempty ∧
      ∃ Y δ : ℝ, 0 < Y ∧ 0 ≤ δ ∧
        (∀ e ∈ G, (1-δ)*Y ≤ ((trackingWedges T G e).card:ℝ) ∧
          ((trackingWedges T G e).card:ℝ) ≤ (1+δ)*Y) ∧
        2*δ*(F.card:ℝ)*Y+(liveSeedOverlap T F G:ℝ) ≤ η i*(F.card:ℝ)*Y) :
    let p := (m₀-3*(n:ℝ))/m₀;
    guardedSeedSurvival T F good n 0 g ≤
      p ^ F.card * Real.exp
        ((F.card:ℝ)* ((∑ i ∈ Finset.range n, 3*η i/(m₀-3*(i:ℝ)))+
          3/(m₀-3*(n:ℝ)))) := by
  let m := m₀-3*(n:ℝ)
  let r := (F.card:ℝ)
  let p := m/m₀
  let b (i : ℕ) := 3*r*(1-η i)/(m₀-3*(i:ℝ))
  have h0 : 0 < m₀ := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hmp : 0 < m := hm
  have hp : 0 < p := div_pos hmp h0
  have hh := guardedSeedSurvival_exp_bound T F good b
    (fun i G h => (hgood i G h).1) ?_ n 0 g
  · apply hh.trans
    have hs : (∑ j ∈ Finset.range n, b (0+j)) =
        r*(∑ j ∈ Finset.range n, 3/(m₀-3*(j:ℝ))) -
        r*(∑ j ∈ Finset.range n, 3*η j/(m₀-3*(j:ℝ))) := by
      rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      simp only [Nat.zero_add,b]
      ring
    have hsum := stoppedSpread_log_lower m₀ n hm
    rw [hs]
    have hj : Real.log (m₀+3)-Real.log (m+3) ≥ Real.log m₀-Real.log m-3/m := by
      have hratio : 0 < (m+3)/m := div_pos (by linarith [hmp]) hmp
      have h := Real.log_le_sub_one_of_pos hratio
      rw [Real.log_div (by linarith [hmp] : m+3 ≠ 0) hmp.ne',
        show (m+3)/m-1 = 3/m by field_simp [hmp.ne']; ring] at h
      have h0' := Real.log_le_log h0 (show m₀ ≤ m₀+3 by linarith)
      linarith
    have hκ := mul_le_mul_of_nonneg_left hj (Nat.cast_nonneg (α := ℝ) F.card)
    have hμ := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg (α := ℝ) F.card)
    have hlog : Real.log (p^F.card) = -r*(Real.log m₀-Real.log m) := by
      rw [Real.log_pow, show p=m/m₀ by rfl, Real.log_div hmp.ne' h0.ne']
      dsimp [r]
      ring
    change _ ≤ p^F.card * Real.exp (r*((∑ i ∈ Finset.range n, 3*η i/(m₀-3*(i:ℝ)))+3/m))
    rw [← Real.exp_log (pow_pos hp _), ← Real.exp_add, hlog]
    apply Real.exp_le_exp.mpr
    change r*(Real.log (m₀+3)-Real.log (m+3)) ≤ r*(∑ j ∈ Finset.range n, 3/(m₀-3*(j:ℝ))) at hμ
    change r*(Real.log m₀-Real.log m-3/m) ≤ r*(Real.log (m₀+3)-Real.log (m+3)) at hκ
    linarith only [hμ,hκ]
  · intro i G hg hs ha
    obtain ⟨_,he,hn,Y,δ,hY,hδ,hcal,hrel⟩ := hgood i G hg
    unfold b
    rw [←he]
    by_cases hi : η i ≤ 1
    · exact good_state_seed_hit_relative_liveOverlap T F G hs ha hn Y δ (η i) hY hδ (hη i) hi hcal hrel
    · refine le_trans ?_ (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      have hni : 1-η i ≤ 0 := by linarith
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
        (by positivity) hni) (Nat.cast_nonneg _)


/-- Uniform actual stopped spread with degree-collision money spent at its
true per-phase scale. Here K=m₀⁻² N corresponds to codegree N pᵢ². -/
theorem guarded_seed_spread_integrated_overlap (T : Finset Offer) (F : Finset Edge)
    (good : ℕ → Graph → Prop) (g : Graph) (m₀ δ K D : ℝ) (n : ℕ)
    (hm : 0 < m₀-3*(n:ℝ)) (hδ : 0 ≤ δ) (hK : 0 < K) (hD : 0 ≤ D)
    (hgood : ∀ i G, good i G → G.Nodup ∧
      (G.toFinset.card:ℝ)=m₀-3*(i:ℝ) ∧ G.toFinset.Nonempty ∧
      (∀ e ∈ G, (1-δ)*(K*(m₀-3*(i:ℝ))^2) ≤ ((trackingWedges T G e).card:ℝ) ∧
          ((trackingWedges T G e).card:ℝ) ≤ (1+δ)*(K*(m₀-3*(i:ℝ))^2)) ∧
      (liveSeedOverlap T F G:ℝ) ≤ 2*D*(F.card:ℝ)) :
    let m := m₀-3*(n:ℝ);
    let p := m/m₀;
    guardedSeedSurvival T F good n 0 g ≤ p ^ F.card *
      Real.exp ((F.card:ℝ)*
        (2*δ*(Real.log m₀-Real.log m)+D/(K*m^2)+3/m)) := by
  let m (i : ℕ) := m₀-3*(i:ℝ)
  let η (i : ℕ) := 2*δ+2*D/(K*m i^2)
  have hη (i : ℕ) : 0 ≤ η i := by dsimp [η]; positivity
  have h0 : 0 < m₀ := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hmn : 0 < m n := hm
  have h := guarded_seed_spread_phase_errors T F good g m₀ n η hm hη ?_
  · refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply add_le_add_left
    have he : (∑ i ∈ Finset.range n, 3*η i/m i) =
        (2*δ)*(∑ i ∈ Finset.range n, 3/m i)+(2*D/K)*(∑ i ∈ Finset.range n, 3/(m i)^3) := by
      rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      have hir : (i:ℝ) ≤ (n:ℝ) := by exact_mod_cast (Finset.mem_range.mp hi).le
      have hp : 0 < m i := by dsimp [m]; linarith
      dsimp [η]
      field_simp [hK.ne',hp.ne']

    rw [he]
    have h1 := mul_le_mul_of_nonneg_left (tracking_reciprocal_edge_sum m₀ n hm)
      (show 0 ≤ 2*δ by positivity)
    have h2 := mul_le_mul_of_nonneg_left (spread_reciprocal_cube_sum m₀ n hm)
      (show 0 ≤ 2*D/K by positivity)
    have h3 : (2*D/K)*(1/2*(1/(m n)^2-1/m₀^2)) ≤ D/(K*(m n)^2) := by
      have he' : (2*D/K)*(1/2*(1/(m n)^2-1/m₀^2)) =
          D/(K*(m n)^2) - D/(K*m₀^2) := by
        field_simp [hK.ne',hmn.ne',h0.ne']

      rw [he']
      exact sub_le_self _ (by positivity)
    exact add_le_add h1 (h2.trans h3)
  · intro i G hg
    obtain ⟨hnd,hme,hne,hcal,hov⟩ := hgood i G hg
    have hpos : 0 < m i := by
      dsimp [m]
      rw [←hme]
      exact_mod_cast Finset.card_pos.mpr hne
    refine ⟨hnd,hme,hne,K*m i^2,δ,by positivity,hδ,hcal,?_⟩
    have he : η i*(F.card:ℝ)*(K*m i^2) =
        2*δ*(F.card:ℝ)*(K*m i^2)+2*D*(F.card:ℝ) := by
      dsimp [η]
      have hKP : K*m i^2 ≠ 0 := (by positivity : 0 < K*m i^2).ne'
      field_simp [hKP]

    rw [he]
    exact add_le_add_right hov _


theorem actual_seed_overlap_max_degree (T : Finset Offer) (F : Finset Edge)
    (V : Finset ℕ) (G : Graph) (D : ℝ)
    (hF : ∀ e ∈ F, e.1 < e.2 ∧ e.1 ∈ V ∧ e.2 ∈ V)
    (hG : ∀ e ∈ G, e.1 < e.2)
    (hdegree : ∀ v ∈ V, ((seedNeighborSet F V v).card:ℝ) ≤ D) :
    (liveSeedOverlap T F G:ℝ) ≤ 2*D*(F.card:ℝ) := by
  have hi (U : Finset ℕ) :
      inducedTrackCount (inducedGuardEdges U) G ≤ U.card^2 :=
    (Finset.card_le_card Finset.inter_subset_right).trans (inducedGuardEdges_card_le U)
  have H := actual_induced_seed_overlap T F V G (1/2) 0 D hF hG
    (by norm_num) (by norm_num) hdegree (fun U _ _ => by
      have hh : (inducedTrackCount (inducedGuardEdges U) G:ℝ) ≤ (U.card:ℝ)^2 := by
        exact_mod_cast hi U
      linarith)
  linarith [show 2*(F.card:ℝ)*(2*(1/2)*D+0)=2*D*(F.card:ℝ) by ring]

/-- Original bounded-degree real-prefix inclusion estimate, with only the
single common actual codegree corridor left as an input. -/
theorem guarded_seed_spread_bounded_degree (T : Finset Offer) (F : Finset Edge)
    (V : Finset ℕ) (hF : ∀ e ∈ F, e.1 < e.2 ∧ e.1 ∈ V ∧ e.2 ∈ V)
    (good : ℕ → Graph → Prop) (g : Graph) (m₀ δ K D : ℝ) (n : ℕ)
    (hm : 0 < m₀-3*(n:ℝ)) (hδ : 0 ≤ δ) (hK : 0 < K) (hD : 0 ≤ D)
    (hdegree : ∀ v ∈ V, ((seedNeighborSet F V v).card:ℝ) ≤ D)
    (hgood : ∀ i G, good i G → G.Nodup ∧
      (G.toFinset.card:ℝ)=m₀-3*(i:ℝ) ∧ G.toFinset.Nonempty ∧ (∀ e ∈ G, e.1 < e.2) ∧
      (∀ e ∈ G, (1-δ)*(K*(m₀-3*(i:ℝ))^2) ≤ ((trackingWedges T G e).card:ℝ) ∧
          ((trackingWedges T G e).card:ℝ) ≤ (1+δ)*(K*(m₀-3*(i:ℝ))^2))) :
    let m := m₀-3*(n:ℝ);
    let p := m/m₀;
    guardedSeedSurvival T F good n 0 g ≤ p ^ F.card *
      Real.exp ((F.card:ℝ)*
        (2*δ*(Real.log m₀-Real.log m)+D/(K*m^2)+3/m)) := by
  apply guarded_seed_spread_integrated_overlap T F good g m₀ δ K D n hm hδ hK hD
  intro i G hg
  obtain ⟨hnd,hme,hne,hcanonical,hcal⟩ := hgood i G hg
  exact ⟨hnd,hme,hne,hcal,actual_seed_overlap_max_degree T F V G D hF hcanonical hdegree⟩

end JSP960.RemovalTerminalLaw
