module

public import TrueFourCycleLongInjectivePhysicalFrameEquiv
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Matrix JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

instance longInjectiveCleanWordFintype {G : Graph} (u : GraphVertex G) (h : ℝ)
    (m : ℕ) (Old : Finset ℕ) (x z : effectivePhysicalSpoke G u) :
    Fintype (LongInjectiveCleanWord u h m Old x z) := by
  classical
  unfold LongInjectiveCleanWord
  infer_instance

/-- Convert the full weighted matrix word to an exact count on the
same physical open label carrier. The absolute discard includes
both internal repetitions and visits to any earlier enrolled label. -/
theorem longInjective_physical_clean_count_sandwich_window (G : Graph) (u : GraphVertex G)
    (hS : ∀ e∈G.toFinset,e.1<e.2) (h : ℝ) (hh : 0<h) (m q : ℕ) (hq : 2*q ≤ m+1)
    (x z : LongInjectiveNeighbour G u) (Old : Finset ℕ) (A B : ℝ) (hA : 0≤A) (hB : 0≤B)
    (hShort : ∀ r>0,r ≤ m+1 → ∀ s t,((effectivePhysicalLink G u h)^r) s t≤A)
    (hLong : ∀ r≥q,r ≤ m+1 → ∀ s t,((effectivePhysicalLink G u h)^r) s t≤B) :
    let E := longInjective_neighbour_spoke G u hS
    let K := effectivePhysicalLink G u h
    let S := (Finset.univ : Finset (effectivePhysicalSpoke G u)).filter
      (fun v=>offEndpoint u.val v.val.val∈Old)
    let C := (Fintype.card (LongInjectiveCleanWord u h m Old (E x) (E z)):ℝ)
    (K^(m+1)) (E x) (E z)-(((m:ℝ)^2+(m:ℝ)*S.card)*(A*B))≤C*(h⁻¹)^(m+1) ∧
    C*(h⁻¹)^(m+1)≤(K^(m+1)) (E x) (E z) := by
  classical
  intro E K S C
  let w := longInjectiveEndpointWord K m (E x) (E z)
  have hK (s t : effectivePhysicalSpoke G u) : 0≤K s t :=
    effective_physical_link_nonneg G u hh.le s t
  have hKp (r : ℕ) (s t : effectivePhysicalSpoke G u) : 0≤(K^r) s t := by
    induction r generalizing s t with
    | zero => simp [Matrix.one_apply,ite_nonneg]
    | succ r hr =>
      rw [pow_succ',Matrix.mul_apply]
      exact sum_nonneg (fun j _=>mul_nonneg (hK s j) (hr j t))
  have hPos (v : Fin m→effectivePhysicalSpoke G u) (hv : 0<w v) : w v=(h⁻¹)^(m+1) := by
    let f := fun i=>E.symm (v i)
    have hF : (fun i=>E (f i))=v := funext fun i=>E.apply_symm_apply (v i)
    have hW := longInjective_physical_endpoint_positive_to_walk G u hS h hh m x z f (hF.symm ▸ hv)
    rw [←hF]
    exact longInjective_physical_endpoint_word_mass G u hS h m x z f hW
  have hEq (v : Fin m→effectivePhysicalSpoke G u) :
      (if longInjectiveEndpointClean m S v then w v else 0) =
        if Function.Injective v ∧ (∀ i,offEndpoint u.val (v i).val.val∉Old) ∧ 0<w v
          then (h⁻¹)^(m+1) else 0 := by
    have hC : longInjectiveEndpointClean m S v ↔
        Function.Injective v ∧ (∀ i,offEndpoint u.val (v i).val.val∉Old) := by
      simp [longInjectiveEndpointClean,S]
    by_cases H : longInjectiveEndpointClean m S v
    · have hh₀ := hC.mp H
      by_cases H' : 0<w v
      · simp [H,H',hh₀,hPos v H',pow_pos hh]
      · have hZ : w v=0 :=
          le_antisymm (le_of_not_gt H') (longInjective_endpoint_word_nonneg K hK m _ _ _)
        simp [H,H',hh₀,hZ]
    · have hh₀ : ¬(Function.Injective v ∧ (∀ i,offEndpoint u.val (v i).val.val∉Old)) :=
        fun H'=>H (hC.mpr H')
      have hh₁ : ¬(Function.Injective v ∧ (∀ i,offEndpoint u.val (v i).val.val∉Old) ∧ 0<w v) :=
        fun H'=>hh₀ ⟨H'.1,H'.2.1⟩
      simp [H,hh₁]
  have hSum :
      (∑ v : Fin m→effectivePhysicalSpoke G u,
        (if longInjectiveEndpointClean m S v then w v else 0))=C*(h⁻¹)^(m+1) := by
    simp_rw [hEq]
    rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,←Fintype.card_subtype]
    rfl
  have hDiscard := longInjective_endpoint_clean_lower_window K hKp A B hA hB q m hq (E x) (E z) S hShort hLong
  change (K^(m+1)) (E x) (E z)-
    (∑ v : Fin m→effectivePhysicalSpoke G u,
      (if longInjectiveEndpointClean m S v then w v else 0))≤_ at hDiscard
  refine ⟨by rw [hSum] at hDiscard; linarith,?_⟩
  rw [←hSum,←longInjective_endpoint_word_sum]
  exact sum_le_sum (fun v _=>by
    by_cases H : longInjectiveEndpointClean m S v
    · simp [H,w]
    · simpa only [H,if_false] using longInjective_endpoint_word_nonneg K hK m (E x) (E z) v)

theorem longInjective_physical_clean_count_sandwich (G : Graph) (u : GraphVertex G)
    (hS : ∀ e∈G.toFinset,e.1<e.2) (h : ℝ) (hh : 0<h) (m q : ℕ) (hq : 2*q ≤ m+1)
    (x z : LongInjectiveNeighbour G u) (Old : Finset ℕ) (A B : ℝ) (hA : 0≤A) (hB : 0≤B)
    (hShort : ∀ r>0,∀ s t,((effectivePhysicalLink G u h)^r) s t≤A)
    (hLong : ∀ r≥q,∀ s t,((effectivePhysicalLink G u h)^r) s t≤B) :
    let E := longInjective_neighbour_spoke G u hS
    let K := effectivePhysicalLink G u h
    let S := (Finset.univ : Finset (effectivePhysicalSpoke G u)).filter
      (fun v=>offEndpoint u.val v.val.val∈Old)
    let C := (Fintype.card (LongInjectiveCleanWord u h m Old (E x) (E z)):ℝ)
    (K^(m+1)) (E x) (E z)-(((m:ℝ)^2+(m:ℝ)*S.card)*(A*B))≤C*(h⁻¹)^(m+1) ∧
    C*(h⁻¹)^(m+1)≤(K^(m+1)) (E x) (E z) := by
  exact longInjective_physical_clean_count_sandwich_window G u hS h hh m q hq x z Old A B hA hB
    (fun p hp _ => hShort p hp) (fun p hp _ => hLong p hp)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
