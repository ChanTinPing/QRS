module

public import CriticalQueryTrueResidualForestNativeCoreJanossyCompare
public import CriticalQueryTrueResidualForestNativeCorePlantedPhysicalToPGW
@[expose] public section

/-! Bad packet events under the independent clipped Poisson catalogue.
An overlap or cross-root edge is paid via two distinct active coordinates,
not by a product bound on the actual retained cores. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO Reference
open scoped Classical
noncomputable section
variable {V I X : Type*} [Fintype V] [DecidableEq V]
  [Fintype I] [DecidableEq I] [Fintype X]

set_option maxHeartbeats 1000000 in
theorem forest_packet_two_coordinate_event (P : I→FiniteLaw X) (i j : I) (hij : i≠j)
    (A B : X→Prop) :
    eventProb (piLaw P) (fun w=>A (w i)∧B (w j))=eventProb (P i) A*eventProb (P j) B := by
  classical
  let g := fun (l : I) (x : X)=>
    if l=i then (if A x then (P l).mass x else 0) else
      if l=j then (if B x then (P l).mass x else 0) else (P l).mass x
  have hg (w : I→X) :
      (if A (w i)∧B (w j) then (piLaw P).mass w else 0)=∏ l,g l (w l) := by
    by_cases hA : A (w i)
    · by_cases hB : B (w j)
      · rw [ite_eq_left ⟨hA,hB⟩]
        change (∏ l,(P l).mass (w l))=_
        apply prod_congr rfl
        intro l _
        by_cases hi : l=i
        · subst l; simp [g,hA]
        · by_cases hj : l=j
          · subst l; simp [g,hB,hij.symm]
          · simp [g,hi,hj]
      · rw [ite_eq_right (fun h=>hB h.2)]
        exact (prod_eq_zero (mem_univ j) (by simp [g,hij.symm,hB])).symm
    · rw [ite_eq_right (fun h=>hA h.1)]
      exact (prod_eq_zero (mem_univ i) (by simp [g,hA])).symm
  have he : eventProb (piLaw P) (fun w=>A (w i)∧B (w j))=∑ w : I→X,∏ l,g l (w l) := by
    unfold eventProb
    apply sum_congr rfl
    intro w _
    by_cases h : A (w i)∧B (w j)
    · simpa only [ite_eq_left h] using hg w
    · simpa only [ite_eq_right h] using hg w
  rw [he,←Fintype.piFinset_univ,sum_prod_piFinset]
  unfold eventProb
  rw [←mul_prod_erase (s:=(univ : Finset I)) (f:=fun l=>∑ x,g l x) (mem_univ i)]
  rw [←mul_prod_erase (s:=univ.erase i) (f:=fun l=>∑ x,g l x) (mem_erase.mpr ⟨hij.symm,mem_univ j⟩)]
  have hOne : (∏ l∈(univ.erase i).erase j,∑ x,g l x)=1 := by
    exact prod_eq_one (fun l hl=>by
      have hi := (mem_erase.mp (mem_erase.mp hl).2).1
      have hj := (mem_erase.mp hl).1
      simp [g,hi,hj,(P l).total])
  rw [hOne,mul_one]
  simp only [g,ite_eq_left rfl,ite_eq_right hij.symm,ite_true]

omit [Fintype V] in
theorem forest_packet_two_root_hit
    (F : I→Finset V) (a : I→ℝ) (ha : ∀ i,0≤a i) (x y : V)
    (R : ℝ) (hR : 0≤R)
    (hx : (∑ i∈univ.filter (fun i=>x∈F i),a i)≤R)
    (hy : (∑ i∈univ.filter (fun i=>y∈F i),a i)≤R) :
    eventProb (piLaw (fun i=>window (a i) (ha i) 2))
      (fun w=>∃ i j, i≠j ∧ x∈F i ∧ y∈F j ∧ w i≠some 0 ∧ w j≠some 0)≤R^2 := by
  classical
  let P := fun i=>window (a i) (ha i) 2
  let S : Finset (I×I) := ((univ.filter (fun i=>x∈F i))×ˢ(univ.filter (fun j=>y∈F j))).filter
    (fun ij=>ij.1≠ij.2)
  let T := (univ.filter (fun i=>x∈F i))×ˢ(univ.filter (fun j=>y∈F j))
  let A := fun i : I×I =>fun w : I→Option (Fin 2)=>w i.1≠some 0∧w i.2≠some 0
  have hE : (fun w=>∃ i j, i≠j ∧ x∈F i ∧ y∈F j ∧ w i≠some 0 ∧ w j≠some 0)=
      (fun w=>∃ i∈S,A i w) := by
    funext w
    apply propext
    constructor
    · rintro ⟨i,j,hij,hi,hj,hi',hj'⟩
      exact ⟨(i,j),mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,hi⟩,mem_filter.mpr ⟨mem_univ _,hj⟩⟩,hij⟩,hi',hj'⟩
    · rintro ⟨⟨i,j⟩,hij,hi,hj⟩
      have h := mem_filter.mp hij
      have h' := mem_product.mp h.1
      exact ⟨i,j,h.2,(mem_filter.mp h'.1).2,(mem_filter.mp h'.2).2,hi,hj⟩
  rw [hE]
  apply (eventProb_union_le (piLaw P) S A).trans
  have hBound (ij : I×I) (hij : ij∈S) :
      eventProb (piLaw P) (A ij)≤a ij.1*a ij.2 := by
    unfold A
    rw [forest_packet_two_coordinate_event P _ _ (mem_filter.mp hij).2
      (fun z=>z≠some 0) (fun z=>z≠some 0)]
    exact mul_le_mul (forest_packet_poisson_activity (a _) (ha _))
      (forest_packet_poisson_activity (a _) (ha _)) (eventProb_nonneg _ _) (ha _)
  refine (sum_le_sum hBound).trans ((sum_le_sum_of_subset_of_nonneg
    (show S⊆T from filter_subset _ _) (fun ij _ _=>mul_nonneg (ha ij.1) (ha ij.2))).trans ?_)
  unfold T
  rw [sum_product,←sum_mul_sum]
  simpa only [pow_two] using mul_le_mul hx hy (sum_nonneg (fun j _=>ha j)) hR

omit [Fintype V] in
theorem forest_packet_weighted_two_root_bad
    (F : I→Finset V) (a : I→ℝ) (ha : ∀ i,0≤a i) (E : Finset (V×V))
    (R : ℝ) (hR : 0≤R)
    (hMass : ∀ x,(∑ i∈univ.filter (fun i=>x∈F i),a i)≤R) :
    eventProb (piLaw (fun i=>window (a i) (ha i) 2))
      (fun w=>∃ xy∈E,∃ i j,i≠j∧xy.1∈F i∧xy.2∈F j∧w i≠some 0∧w j≠some 0)≤(E.card:ℝ)*R^2 := by
  classical
  apply (eventProb_union_le _ E _).trans
  simpa using (sum_le_sum (s:=E) fun xy _=>
    forest_packet_two_root_hit F a ha xy.1 xy.2 R hR (hMass _) (hMass _))

#print axioms forest_packet_weighted_two_root_bad
end
end JSP960.CriticalQuery.FixedSample

