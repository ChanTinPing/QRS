module

public import BookPrivateCavitySameMReservoirPhysicalSwitchCounts
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM.Reservoir
open Classical
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

def outsideBudget (M : ℕ) (X : RowState V) : ℕ := M-X.1.card-X.2.card

noncomputable def rowResidualTarget (F : Finset (Sym2 V)) (p : Finset V) (X : RowState V) : Finset V :=
  symmDiff (incidenceBoundary outsideEndpoints F) (shiftedOutsideTarget p X.1 X.2)

noncomputable def rowWeight (F R : Finset (Sym2 V)) (p : Finset V) (uv : Bool) (M : ℕ)
    (X : RowState V) : ℝ :=
  (rowCompletionRoster F R X.1 X.2 uv (outsideBudget M X) p).card

theorem rowSwitch_new_block_bound (F : Finset (Sym2 V)) (uv : Bool) (J X Y : RowState V)
    (L : Finset (Sym2 V)) (hV : Nonempty V) (h : actualRowSwitchRel F uv J X Y=true) :
    (rowReservoir L X.1 X.2\rowReservoir L Y.1 Y.2).card≤X.1.card+X.2.card := by
  obtain ⟨pq,_,rfl⟩ := (actualRowSwitchRel_iff F uv J X Y).mp h
  let z := Classical.choice hV
  have hsub (p : Option V) (I J : Finset V) :
      addPlacebo p (I\J) ⊆ insert (p.getD z) I := by
    cases p with
    | none => exact Finset.sdiff_subset.trans (Finset.subset_insert _ _)
    | some u =>
      intro v hv
      exact (Finset.mem_insert.mp hv).elim (fun he => Finset.mem_insert.mpr (Or.inl he))
        (fun hh => Finset.mem_insert_of_mem (Finset.mem_sdiff.mp hh).1)
  exact rowReservoir_new_blocked L X.1 X.2 _ _ _ _ (hsub pq.1 _ _) (hsub pq.2 _ _)

theorem rowSwitchOutsideBudget_shift (F : Finset (Sym2 V)) (uv : Bool) (J X Y : RowState V)
    (M : ℕ) (hM : F.card+X.1.card+X.2.card<M) (hJ₁ : J.1⊆X.1) (hJ₂ : J.2⊆X.2)
    (h : actualRowSwitchRel F uv J X Y=true) :
    let t := outsideBudget M X-F.card
    let s := J.1.card+J.2.card-rowSwitchAdded J
    0<t ∧ F.card≤outsideBudget M X ∧ F.card≤outsideBudget M Y ∧
      outsideBudget M Y-F.card=t+s := by
  obtain ⟨pq,hq,rfl⟩ := (actualRowSwitchRel_iff F uv J X Y).mp h
  obtain ⟨h₁,h₂,_,_,hSum⟩ := rowSwitchOutput_size_parity F uv J X pq hJ₁ hJ₂ hq
  dsimp only [outsideBudget]
  omega

theorem actual_row_weight_ratio (F R : Finset (Sym2 V)) (p : Finset V) (uv : Bool) (M : ℕ)
    (J X Y : RowState V) (Δ d : ℕ) (z c : ℝ)
    (hV : Nonempty V) (hz : 0≤z) (hz₄ : z≤1/4) (hc : 0<c)
    (hX : twoRowsOkay F X.1 X.2 uv) (hY : twoRowsOkay F Y.1 Y.2 uv)
    (hNoLoop : ∀e∈F∪R,¬e.IsDiag) (hD : Disjoint F R)
    (hCap₁ : X.1.card≤d) (hCap₂ : X.2.card≤d) (hM : F.card+X.1.card+X.2.card<M)
    (hJ₁ : J.1⊆X.1) (hJ₂ : J.2⊆X.2) (hSwitch : actualRowSwitchRel F uv J X Y=true)
    (hHyp : let L := availablePositions physicalTriangleSites F R
      let A := reservoirTriangles physicalTriangleSites F L
      let C := privateEdges F
      let L₀ := rowReservoir L X.1 X.2
      let L₁ := rowReservoir L Y.1 Y.2
      let H := L₀∩L₁
      let t := outsideBudget M X-F.card
      let s := J.1.card+J.2.card-rowSwitchAdded J
      Admissible Δ L A C ∧ (∀ k∈A,2≤(C k).card) ∧
      0<H.card-(t+s)*(1+3*Δ) ∧
      ((t+s+1:ℕ):ℝ)/((H.card-(t+s)*(1+3*Δ):ℕ):ℝ)≤z ∧
      ((exactParityRoster L₀ (restrictConstraints A C L₀) C t outsideEndpoints (rowResidualTarget F p X)).card:ℝ)≤
        2*c*((exactRoster L₀ (restrictConstraints A C L₀) C t).card:ℝ) ∧
      c*((exactRoster H (restrictConstraints A C H) C (t+s)).card:ℝ)≤
        ((exactParityRoster H (restrictConstraints A C H) C (t+s) outsideEndpoints (rowResidualTarget F p Y)).card:ℝ)) :
    rowWeight F R p uv M X≤
      (2*Real.exp (4*d*z))*z^(J.1.card+J.2.card-rowSwitchAdded J)*rowWeight F R p uv M Y := by
  let L := availablePositions physicalTriangleSites F R
  let L₀ := rowReservoir L X.1 X.2
  let L₁ := rowReservoir L Y.1 Y.2
  let A := reservoirTriangles physicalTriangleSites F L
  let C := privateEdges F
  let t := outsideBudget M X-F.card
  let s := J.1.card+J.2.card-rowSwitchAdded J
  obtain ⟨hAdm,hBare,hPos,hRat,hP₀,hP₁⟩ := hHyp
  obtain ⟨ht,hMX,hMY,hShift⟩ := rowSwitchOutsideBudget_shift F uv J X Y M hM hJ₁ hJ₂ hSwitch
  have hL := rowSwitch_new_block_bound F uv J X Y L hV hSwitch
  have hLoss' : ((L₀\L₁).card:ℝ)≤2*d := by
    have hCap : (L₀\L₁).card≤2*d := by
      change (L₀\L₁).card≤X.1.card+X.2.card at hL
      omega
    exact_mod_cast hCap
  have hLoss : z*((L₀\L₁).card:ℝ)≤2*d*z := by nlinarith [mul_le_mul_of_nonneg_left hLoss' hz]
  have hOld := admissible_restrict hAdm (rowReservoir_subset L X.1 X.2)
  have h := exact_parity_switch_count L₀ L₁ A C outsideEndpoints (rowResidualTarget F p X)
    (rowResidualTarget F p Y) Δ t s z (2*d*z) c ht hz hz₄ hc hLoss hOld
    (fun k hk => hBare k (Finset.mem_filter.mp hk).1) ⟨hPos,hRat⟩ hP₀ hP₁
  have hWX : rowWeight F R p uv M X =
      ((exactParityRoster L₀ (restrictConstraints A C L₀) C t outsideEndpoints (rowResidualTarget F p X)).card:ℝ) := by
    exact congrArg (fun k:ℕ => (k:ℝ)) (rowCompletionRoster_card_kernel F R X.1 X.2 uv (outsideBudget M X) p hX hNoLoop hD hMX)
  have hWY : rowWeight F R p uv M Y =
      ((exactParityRoster L₁ (restrictConstraints A C L₁) C (t+s) outsideEndpoints (rowResidualTarget F p Y)).card:ℝ) := by
    rw [←hShift]
    exact congrArg (fun k:ℕ => (k:ℝ)) (rowCompletionRoster_card_kernel F R Y.1 Y.2 uv (outsideBudget M Y) p hY hNoLoop hD hMY)
  rw [hWX,hWY]
  have hh : 2*(2*(d:ℝ)*z)=4*d*z := by ring
  rw [hh] at h
  exact h

end JSP960.BookPrivateCavity.SameM.Reservoir

