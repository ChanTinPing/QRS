module

public import BookPrivateCavityDegenerateBounds
@[expose] public section

namespace JSP960.BookPrivateCavity
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookJointSurvival
open scoped BigOperators
noncomputable local instance : DecidableEq Offer := Classical.decEq _
noncomputable local instance (g : Graph) (os : Finset Offer)
    (hw : ∀ a ∈ os, Eligible g a) (x : GraphVertex g) :
    DecidableRel (linkRelation g os hw x) := fun _ _ => Classical.propDecidable _

noncomputable def linkEndpointFin {N : ℕ} {g : Graph}
    (hSorted : ∀ e ∈ g.toFinset, e.1 < e.2)
    (hBounds : ∀ e ∈ g.toFinset, e.2 < N) (u : GraphVertex g) (e : CutEdge g) : Fin N :=
  ⟨offEndpoint u.1 e.1,by
    have h := hBounds _ e.2
    have hh := hSorted _ e.2
    unfold offEndpoint
    split <;> omega⟩

theorem linkEndpointFin_inj {N : ℕ} {g : Graph}
    (hSorted : ∀ e ∈ g.toFinset, e.1 < e.2)
    (hBounds : ∀ e ∈ g.toFinset, e.2 < N) (u : GraphVertex g) {e f : CutEdge g}
    (he : endpointOf e.1 u.1) (hf : endpointOf f.1 u.1)
    (h : linkEndpointFin hSorted hBounds u e = linkEndpointFin hSorted hBounds u f) : e = f := by
  apply Subtype.ext
  have hh := congrArg Fin.val h
  change offEndpoint u.1 e.1 = offEndpoint u.1 f.1 at hh
  rw [← (star_edge_offEndpoint _ _ (hSorted _ e.2) he).1,
    ← (star_edge_offEndpoint _ _ (hSorted _ f.2) hf).1,hh]

theorem physical_link_degree_bound {N : ℕ} {g : Graph}
    (os : Finset Offer) (hw : ∀ a ∈ os, Eligible g a)
    (hpool : ∀ a, Eligible g a → a ∈ os)
    (hSorted : ∀ e ∈ g.toFinset, e.1 < e.2)
    (hBounds : ∀ e ∈ g.toFinset, e.2 < N) (u : GraphVertex g)
    {Δ : ℕ} (hHi : ∀ e ∈ g.toFinset, (edgeHitChoices os e).card ≤ Δ)
    (e : CutEdge g) : Fintype.card {f // linkRelation g os hw u e f} ≤ Δ := by
  classical
  let fE := linkEndpointFin hSorted hBounds u
  let enc (f : {f // linkRelation g os hw u e f}) :
      {y // wheelLink g u.1 (fE e) y} := by
    have hf := (actual_link_spokes g os hw hpool hSorted u e f.1).mp f.2
    have he1 := (star_edge_offEndpoint _ _ (hSorted _ e.2) hf.1).1
    have he2 := (star_edge_offEndpoint _ _ (hSorted _ f.1.2) hf.2.1).1
    refine ⟨fE f.1,?_⟩
    change edge u.1 (offEndpoint u.1 e.1) ∈ g.toFinset ∧
      edge u.1 (offEndpoint u.1 f.1.1) ∈ g.toFinset ∧ _
    rw [he1,he2]
    exact ⟨e.2,f.1.2,hf.2.2.2⟩
  have hinj : Function.Injective enc := fun f j h =>
    Subtype.ext (linkEndpointFin_inj hSorted hBounds u f.2.2.1 j.2.2.1
      (congrArg Subtype.val h))
  exact (Fintype.card_le_of_injective enc hinj).trans
    (wheel_degree_from_actual_codegree g os hpool (fun a ha => ne_of_lt (hSorted a ha)) hHi _)

theorem physical_nondegenerate_trace_bound
    (N r : ℕ) (g : Graph) (os : Finset Offer) (hw : ∀ a ∈ os, Eligible g a)
    (hpool : ∀ a, Eligible g a → a ∈ os)
    (hSorted : ∀ e ∈ g.toFinset, e.1 < e.2)
    (hBounds : ∀ e ∈ g.toFinset, e.2 < N) (u : GraphVertex g)
    {D C : ℝ} {Δ : ℕ} (hD : 1 ≤ D) (hΔpos : 1 ≤ Δ) (hΔ : (Δ:ℝ) ≤ 2*D)
    (hHi : ∀ e ∈ g.toFinset, (edgeHitChoices os e).card ≤ Δ)
    (hC : 0 ≤ C)
    (hWheel : ∀ b : ℕ, b+3 < r+3 →
      ((motifLive (Finset.univ : Finset (WheelEmbedding N b u.1)) wheelRequired g).card:ℝ) ≤
        C * D^(b+3)) :
    let trace := physicalLocalTrace g os hw D u (r+3)
    let main := ((motifLive (Finset.univ : Finset (WheelEmbedding N r u.1))
      wheelRequired g).card:ℝ)/D^(r+3)
    main ≤ trace ∧ trace ≤ main + ((r+3):ℝ)^(r+3) *
      ((N:ℝ)*(2*D)^((r+3)/2) + C*2^(r+3)*D^(r+2))/D^(r+3) := by
  classical
  dsimp
  let adj := linkRelation g os hw u
  let active : Finset (CutEdge g) := Finset.univ.filter (fun e => endpointOf e.1 u.1)
  have hAct (e f : CutEdge g) (h : adj e f) : e ∈ active :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.1⟩
  have hActN : active.card ≤ N := by
    let enc (e : active) := linkEndpointFin hSorted hBounds u e.1
    have he : Function.Injective enc := fun a b h => Subtype.ext (linkEndpointFin_inj hSorted hBounds u
      (Finset.mem_filter.mp a.2).2 (Finset.mem_filter.mp b.2).2 h)
    simpa using Fintype.card_le_of_injective enc he
  have hSym : Std.Symm adj := by
    constructor
    rintro e f ⟨he,hf,hne,a,ha,hb⟩
    exact ⟨hf,he,hne.symm,a,hb,ha⟩
  have hLoop : Std.Irrefl adj := ⟨fun _ h => h.2.2.1 rfl⟩
  have hCyc (b : ℕ) (hb : b+3 < r+3) :
      (Fintype.card (SimpleCycleTuple adj b):ℝ) ≤ C*D^(b+3) := by
    rw [show Fintype.card (SimpleCycleTuple adj b) = _ from
      simple_link_cycle_count N b g os hw hpool hSorted hBounds u]
    exact hWheel b hb
  have hDeg := pattern_degenerate_count hSym hLoop hΔpos hD hΔ
    (physical_link_degree_bound os hw hpool hSorted hBounds u hHi) active hAct hC hCyc
  rw [physicalLink_trace_walk,physical_walk_simple_degenerate_split N r g os hw hpool hSorted hBounds u,
    Nat.cast_add, inv_pow,mul_comm, ← div_eq_mul_inv,add_div]
  constructor
  · exact le_add_of_nonneg_right (by positivity)
  · apply add_le_add_right
    apply div_le_div_of_nonneg_right _ (by positivity)
    refine hDeg.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact add_le_add_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hActN) (by positivity)) _

theorem max_square_lower (x : ℝ) : 1-2*x ≤ (max 0 (1-x))^2 := by
  by_cases hx : x ≤ 1
  · rw [max_eq_right (by linarith)]
    nlinarith [sq_nonneg x]
  · have hh : 0 ≤ (max 0 (1-x))^2 := sq_nonneg _
    linarith [lt_of_not_ge hx]

/-- The precise scalar budget needed to invoke the dyadic local spectral
bridge from actual short wheels and actual live codegrees. -/
theorem physical_dyadic_walk_bound_of_wheels
    (N j : ℕ) (hj : 3 ≤ 2^(j+1))
    (g : Graph) (os : Finset Offer) (hw : ∀ a ∈ os, Eligible g a)
    (hpool : ∀ a, Eligible g a → a ∈ os)
    (hSorted : ∀ e ∈ g.toFinset, e.1 < e.2)
    (hBounds : ∀ e ∈ g.toFinset, e.2 < N) (u : GraphVertex g)
    {D C η δ β : ℝ} {Δ : ℕ} (hD : 1 ≤ D) (hΔpos : 1 ≤ Δ) (hΔ : (Δ:ℝ) ≤ 2*D)
    (hHi : ∀ e ∈ g.toFinset, (edgeHitChoices os e).card ≤ Δ)
    (hC : 0 ≤ C)
    (hWheel : ∀ b : ℕ, b+3 < 2^(j+1) →
      ((motifLive (Finset.univ : Finset (WheelEmbedding N b u.1)) wheelRequired g).card:ℝ) ≤
        C * D^(b+3))
    (hMain : ((motifLive (Finset.univ : Finset (WheelEmbedding N (2^(j+1)-3) u.1))
      wheelRequired g).card:ℝ)/D^(2^(j+1)) ≤ 1+η)
    (hBudget : η + ((2^(j+1):ℕ):ℝ)^(2^(j+1)) *
        ((N:ℝ)*(2*D)^(2^j) + C*2^(2^(j+1))*D^(2^(j+1)-1))/D^(2^(j+1)) +
      2*δ*(∑ i ∈ Finset.range (2^j),(1+δ)^i) ≤ β^(2^(j+1))) :
    (D⁻¹)^(2^(j+1)) * (closedWalkCount (linkRelation g os hw u) (2^(j+1)) : ℝ) ≤
      (max 0 (1-δ*(∑ i ∈ Finset.range (2^j),(1+δ)^i)))^2 + β^(2^(j+1)) := by
  let k := 2^(j+1)
  have hK : k-3+3 = k := by dsimp [k]; omega
  have hK2 : k/2 = 2^j := by simp [k,pow_succ]
  have hK3 : k-3+2 = k-1 := by omega
  have hh := (physical_nondegenerate_trace_bound N (k-3) g os hw hpool hSorted hBounds u
    hD hΔpos hΔ hHi hC (fun b hb => hWheel b (by simpa [hK] using hb))).2
  have hKcast : ((k-3:ℕ):ℝ)+3 = (k:ℝ) := by exact_mod_cast hK
  rw [hK,hK2,hK3,hKcast] at hh
  dsimp only [k] at hh
  have hlow := max_square_lower (δ*(∑ i ∈ Finset.range (2^j),(1+δ)^i))
  rw [← physicalLink_trace_walk]
  linarith only [hh,hMain,hBudget,hlow]

end JSP960.BookPrivateCavity

