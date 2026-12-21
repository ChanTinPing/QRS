module

public import RemovalTerminalLawEarlyTrackingBFLRolePhysicalDrift
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess
open scoped BigOperators

theorem bflRole_inherited_sum_le (s : LadderState) (hs : LadderGood s)
    (N : ℕ) (a b : Fin N) (T : Finset Offer) (g : Graph) (K : ℝ)
    (hK : ∀ e∈g,((trackingWedges T g e).card:ℝ)≤K) :
    (∑ e∈s.edges,bflRoleNumerator s hs.1 N a b T g e)≤
      (s.edges.card:ℝ)*((bflRootedCopies s hs.1 N a b g:ℝ)*K) := by
  classical
  let P := liveRootedExtensions (bflEmbeddingRoster s hs.1 N a b) (bflTestEdges s) g
  have hP : ∑ e∈s.edges,bflRoleNumerator s hs.1 N a b T g e ≤
      ∑ _∈s.edges,(P.card:ℝ)*K := by
    apply Finset.sum_le_sum
    intro e he
    unfold bflRoleNumerator
    have H := Finset.sum_le_sum
      (fun f : Fin (s.last+1)→Fin N => fun hf : f∈P =>
        hK _ (((bflRootedCopies_mem_iff s hs.1 N a b g f).mp hf).2.2.2 e he))
    rw [Finset.sum_const,nsmul_eq_mul] at H
    exact H
  exact hP.trans_eq (by simp [P,bflRootedCopies,nsmul_eq_mul])

theorem bflRole_overlap_abs_budget (s t : LadderState) (hs : LadderGood s) (ht : LadderGood t)
    (N : ℕ) (a b : Fin N) (T : Finset Offer) (g : Graph)
    (q q' : ℝ) (h₀ : 0≤q') (hq : q'≤q) :
    |bflRoleOverlap t ht.1 N a b T g-q'*bflRoleOverlap s hs.1 N a b T g|≤
      (bflRootedCopies t ht.1 N a b g:ℝ)*(t.edges.card.choose 2:ℝ)+
        q*(bflRootedCopies s hs.1 N a b g:ℝ)*(s.edges.card.choose 2:ℝ) := by
  obtain ⟨hT,hT'⟩ := bflRole_overlap_budget t ht N a b T g
  obtain ⟨hS,hS'⟩ := bflRole_overlap_budget s hs N a b T g
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg hT,abs_of_nonneg (mul_nonneg h₀ hS),mul_assoc]
  exact add_le_add hT' ((mul_le_mul_of_nonneg_right hq hS).trans
    (mul_le_mul_of_nonneg_left hS' (h₀.trans hq)))

/-- All finite terms besides the per-role approximation are paid by actual
live incidence caps and exact overlap rank. -/
theorem bflRole_mass_remainder_le (s t : LadderState) (hs : LadderGood s) (ht : LadderGood t)
    (N : ℕ) (a b : Fin N) (T : Finset Offer) (g : Graph)
    (q x K : ℝ) (hq : 0≤q) (hx : 0≤x) (hx' : x≤1)
    (hQ : (liveProposals T g).Nonempty)
    (hK : ∀ e∈g,((trackingWedges T g e).card:ℝ)≤K) :
    let U := t.edges \ s.edges
    let Q := ((liveProposals T g).card:ℝ)
    let q' := q*(1-x)^U.card
    let W := (bflRootedCopies t ht.1 N a b g:ℝ)
    let V := (bflRootedCopies s hs.1 N a b g:ℝ)
    let H := ∑ ed∈s.edges,bflRoleNumerator s hs.1 N a b T g ed
    let O := bflRoleOverlap t ht.1 N a b T g-q'*bflRoleOverlap s hs.1 N a b T g
    q*(U.card.choose 2:ℝ)*x^2*V+q*(U.card:ℝ)*x*H/Q+|O|/Q≤
      (q*V)*((U.card.choose 2:ℝ)*x^2+(U.card:ℝ)*(s.edges.card:ℝ)*x*K/Q)+
      (W*(t.edges.card.choose 2:ℝ)+(q*V)*(s.edges.card.choose 2:ℝ))/Q := by
  classical
  dsimp only
  let U := t.edges \ s.edges
  let Q := ((liveProposals T g).card:ℝ)
  let q' := q*(1-x)^U.card
  let W := (bflRootedCopies t ht.1 N a b g:ℝ)
  let V := (bflRootedCopies s hs.1 N a b g:ℝ)
  let H := ∑ ed∈s.edges,bflRoleNumerator s hs.1 N a b T g ed
  let O := bflRoleOverlap t ht.1 N a b T g-q'*bflRoleOverlap s hs.1 N a b T g
  have hQ₀ : 0<Q := by
    change (0:ℝ)<(liveProposals T g).card
    exact_mod_cast Finset.card_pos.mpr hQ
  have h₀ : 0≤q' := mul_nonneg hq (pow_nonneg (sub_nonneg.mpr hx') _)
  have hq' : q'≤q := by
    simpa only [q',mul_one] using (mul_le_mul_of_nonneg_left
      (pow_le_one₀ (n:=U.card) (sub_nonneg.mpr hx') (by linarith : 1-x≤1)) hq)
  have hH : H≤(s.edges.card:ℝ)*(V*K) := bflRole_inherited_sum_le s hs N a b T g K hK
  have hO : |O|≤W*(t.edges.card.choose 2:ℝ)+q*V*(s.edges.card.choose 2:ℝ) :=
    bflRole_overlap_abs_budget s t hs ht N a b T g q q' h₀ hq'
  change q*(U.card.choose 2:ℝ)*x^2*V+q*(U.card:ℝ)*x*H/Q+|O|/Q≤_
  calc
    _ ≤ q*(U.card.choose 2:ℝ)*x^2*V+
        q*(U.card:ℝ)*x*((s.edges.card:ℝ)*(V*K))/Q+
        (W*(t.edges.card.choose 2:ℝ)+q*V*(s.edges.card.choose 2:ℝ))/Q :=
      add_le_add (add_le_add_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hH (by positivity)) hQ₀.le) _)
        (div_le_div_of_nonneg_right hO hQ₀.le)
    _ = _ := by dsimp only [W,V,Q,U]; ring

end JSP960.RemovalTerminalLaw
