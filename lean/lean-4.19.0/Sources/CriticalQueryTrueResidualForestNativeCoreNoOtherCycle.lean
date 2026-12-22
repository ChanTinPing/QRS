module

public import CriticalQueryTrueResidualForestNativeCoreClosedCensus
public import Mathlib.Data.Finset.Max
@[expose] public section

/-! A truly closed planted forest cannot conceal another cycle in its
decoration. The proof only uses a birth ranking and the physical
at-most-one-older-neighbour property. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem forest_fin_two_cycle_ne (m : ℕ) (hm : 3≤m+1) (i : Fin (m+1)) :
    i+1≠i-1 := by
  intro h
  have h2 : (2:Fin (m+1))=0 := by
    have : i+1+1=i := by rw [h,sub_add_cancel]
    calc
      (2:Fin (m+1))=(i+1+1)-i := by
        have htwo : (1:Fin (m+1))+1=2 := by
          apply Fin.ext
          rw [Fin.val_add]
          change (1%(m+1)+1%(m+1))%(m+1)=2%(m+1)
          rw [Nat.mod_eq_of_lt (show 1<m+1 by omega)]
        rw [add_assoc,htwo,add_comm i,add_sub_cancel_right]
      _=0 := by rw [this,sub_self]
  have hv := congrArg Fin.val h2
  change 2%(m+1)=0 at hv
  rw [Nat.mod_eq_of_lt (show 2<m+1 by omega)] at hv
  omega

omit [Fintype V] in
theorem forest_chordless_cycle_support_older_unique
    (G : SimpleGraph V) (C F : Finset V) (hC : C⊆F)
    (hCore : forestChordlessCycleSupport G C)
    (seed : Finset V) (rank : V→ℕ) (s : ℕ)
    (hRankSeed : ∀ x∈F,x∈seed↔ rank x<s)
    (hOlder : ∀ x∈F,x∉seed→∀ a∈F,∀ b∈F,G.Adj x a→G.Adj x b→
      rank a≤rank x→ rank b≤rank x→a=b) :
    C⊆seed := by
  obtain ⟨m,hm,e,hA,_,he⟩ := hCore
  let u : Fin (m+1) := 0
  obtain ⟨i,_,hMax⟩ := exists_max_image (univ : Finset (Fin (m+1)))
    (fun j=>rank (e j)) ⟨u,mem_univ _⟩
  have hM (j : Fin (m+1)) : e j∈F := hC (he ▸ mem_image.mpr ⟨j,mem_univ _,rfl⟩)
  have hs : e i∈seed := by
    by_contra hn
    have hA' : G.Adj (e i) (e (i-1)) := by
      have h := hA (i-1)
      rw [sub_add_cancel] at h
      exact h.symm
    exact forest_fin_two_cycle_ne m hm i
      (e.injective (hOlder (e i) (hM i) hn _ (hM _) _ (hM _) (hA i) hA'
        (hMax _ (mem_univ _)) (hMax _ (mem_univ _))))
  intro x hx
  rw [←he] at hx
  obtain ⟨j,_,rfl⟩ := mem_image.mp hx
  exact (hRankSeed _ (hM _)).mpr
    ((hMax _ (mem_univ _)).trans_lt ((hRankSeed _ (hM _)).mp hs))

omit [Fintype V] in
theorem forest_chordless_cycle_subcycle_eq
    (G : SimpleGraph V) (C D : Finset V)
    (hC : forestChordlessCycleSupport G C) (hD : forestChordlessCycleSupport G D)
    (hSub : C⊆D) :
    C=D := by
  obtain ⟨m,hm,e,hA,hI,he⟩ := hD
  obtain ⟨n,hn,f,hB,_,hf⟩ := hC
  have heM (j : Fin (m+1)) : e j∈D := he ▸ mem_image.mpr ⟨j,mem_univ _,rfl⟩
  have hfM (j : Fin (n+1)) : f j∈C := hf ▸ mem_image.mpr ⟨j,mem_univ _,rfl⟩
  let P := (univ : Finset (Fin (m+1))).filter (fun i=>e i∈C)
  have hNonempty : P.Nonempty := by
    have hp := hSub (hfM 0)
    rw [←he] at hp
    obtain ⟨i,hi,ha⟩ := mem_image.mp hp
    exact ⟨i,mem_filter.mpr ⟨hi,ha ▸ hfM 0⟩⟩
  have hSucc (i : Fin (m+1)) (hi : i∈P) : i+1∈P := by
    have ha := (mem_filter.mp hi).2
    rw [←hf] at ha
    obtain ⟨j,_,hj⟩ := mem_image.mp ha
    have hD' := hSub (hfM (j+1))
    have hD'' := hSub (hfM (j-1))
    rw [←he] at hD' hD''
    obtain ⟨a,_,hJa⟩ := mem_image.mp hD'
    obtain ⟨b,_,hJb⟩ := mem_image.mp hD''
    have hNe : a≠b := by
      intro hab
      exact forest_fin_two_cycle_ne n hn j (f.injective (hJa.symm.trans ((congrArg e hab).trans hJb)))
    have hAdj : G.Adj (f j) (f (j-1)) := by
      have h := hB (j-1)
      rw [sub_add_cancel] at h
      exact h.symm
    have hNearA := hI i a (by rw [←hj,hJa]; exact hB j)
    have hNearB := hI i b (by rw [←hj,hJb]; exact hAdj)
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases hNearA with hA'|hA'
    · rw [←hA',hJa]
      exact hfM _
    · rcases hNearB with hB'|hB'
      · rw [←hB',hJb]
        exact hfM _
      · exact (hNe (hA'.trans hB'.symm)).elim
  have hAll := forest_fin_cycle_nonempty_closed (m+1) P hNonempty hSucc
  apply Subset.antisymm hSub
  intro x hx
  rw [←he] at hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  exact (mem_filter.mp (hAll.symm ▸ hi : i∈P)).2

omit [Fintype V] in
theorem forest_chordless_cycle_disjoint_packet
    (G : SimpleGraph V) (B : Finset (Finset V)) (D : Finset V)
    (hD : forestChordlessCycleSupport G D) (hSub : D⊆B.biUnion id)
    (hCore : ∀ C∈B,forestChordlessCycleSupport G C)
    (hCross : ∀ A∈B,∀ C∈B,A≠C→∀ x∈A,∀ y∈C,¬G.Adj x y) :
    D∈B := by
  classical
  obtain ⟨m,hm,e,hA,hI,he⟩ := hD
  have ht : e 0∈D := he ▸ mem_image.mpr ⟨0,mem_univ _,rfl⟩
  obtain ⟨C,hC,hC0⟩ := mem_biUnion.mp (hSub ht)
  let I := (univ : Finset (Fin (m+1))).filter (fun i=>e i∈C)
  have hI' : I.Nonempty := ⟨0,mem_filter.mpr ⟨mem_univ _,hC0⟩⟩
  have hs (i : Fin (m+1)) (hi : i∈I) : i+1∈I := by
    have hj : e (i+1)∈D := he ▸ mem_image.mpr ⟨i+1,mem_univ _,rfl⟩
    obtain ⟨C',hC',hCx⟩ := mem_biUnion.mp (hSub hj)
    by_cases hEq : C'=C
    · exact mem_filter.mpr ⟨mem_univ _,hEq ▸ hCx⟩
    · exact (hCross C hC C' hC' (Ne.symm hEq) (e i) (mem_filter.mp hi).2 _ hCx (hA i)).elim
  have hAll := forest_fin_cycle_nonempty_closed (m+1) I hI' hs
  have hSubset : D⊆C := by
    intro x hx
    rw [←he] at hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp (hAll.symm ▸ hi : i∈I)).2
  have hEq := forest_chordless_cycle_subcycle_eq G D C ⟨m,hm,e,hA,hI,he⟩ (hCore C hC) hSubset
  exact hEq ▸ hC

#print axioms forest_chordless_cycle_support_older_unique
#print axioms forest_chordless_cycle_subcycle_eq
#print axioms forest_chordless_cycle_disjoint_packet
end
end JSP960.CriticalQuery.FixedSample

