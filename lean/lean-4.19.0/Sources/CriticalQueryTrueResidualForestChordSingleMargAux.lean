module

public import CriticalQueryTrueResidualForestChordParentSamePiece
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V X : Type*} [DecidableEq V]

omit [DecidableEq V] in
theorem forest_chart_nonempty_root (C : ForestMarkedChart V X) (H : Finset X)
    (S : Finset V) (r : V→ℕ) (hC : C.Valid H S r) (hne : S.Nonempty) :
    ∃ i∈S,C.parent i=none := by
  have h : ∀ n i,i∈S → r i=n → ∃ j∈S,C.parent j=none := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro i hi he
      cases hP : C.parent i with
      | none => exact ⟨i,hi,hP⟩
      | some j =>
        obtain ⟨hj,hr⟩:=hC.1 i hi j hP
        exact ih (r j) (he ▸ hr) j hj rfl
  obtain ⟨i,hi⟩:=hne
  exact h (r i) i hi rfl

theorem forest_chart_single_mark_reduced (C : ForestMarkedChart V X) (H : Finset X)
    (S : Finset V) (r : V→ℕ) (hC : C.Valid H S r) (i : V) (hi : i∈S)
    (hBranch : ∀ j∈S,j≠i → 2≤(C.children S j).card) : S={i} := by
  classical
  obtain ⟨root,hroot,hNone⟩:=forest_chart_nonempty_root C H S r hC ⟨i,hi⟩
  let e : V ↪ Option V := ⟨some,fun _ _ h=>Option.some.inj h⟩
  have hf := sum_card_fiberwise_eq_card_filter S (S.map e) C.parent
  rw [sum_map] at hf
  have hu : (∑ j∈S,(C.children S j).card) ≤ S.card-1 := by
    change (∑ j∈S,(S.filter (fun v=>C.parent v=e j)).card) ≤ _
    rw [hf,←card_erase_of_mem hroot]
    apply card_le_card
    intro v hv
    have hr : v≠root := by
      intro he
      subst v
      have hh := (mem_filter.mp hv).2
      rw [hNone] at hh
      obtain ⟨k,_,hk⟩:=mem_map.mp hh
      exact Option.some_ne_none _ hk
    exact mem_erase.mpr ⟨hr,(mem_filter.mp hv).1⟩
  have hl : 2*(S.card-1)≤∑ j∈S,(C.children S j).card := by
    rw [←card_erase_of_mem hi]
    calc
      _ = ∑ _j∈S.erase i,(2:ℕ) := by simp; ring
      _ ≤ ∑ j∈S.erase i,(C.children S j).card := sum_le_sum (fun j hj=>
        hBranch j (mem_erase.mp hj).2 (mem_erase.mp hj).1)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _=>Nat.zero_le _)
  have hpos := card_pos.mpr (show S.Nonempty from ⟨i,hi⟩)
  have hcard : S.card=1 := by omega
  apply eq_of_subset_of_card_le
  · intro j hj
    have he : j=i := card_le_one.mp hcard.le j hj i hi
    simp [he]
  · simp [hcard]

omit [DecidableEq V] in
theorem forest_chart_contract_keeps_marginals_aux (C : ForestMarkedChart V X)
    (H : Finset X) (S : Finset V) (p : Option X) (μ : V→X→ℝ)
    (hμ : C.Marginals H S p μ) (u v : V) (hu : u∈S) (hv : v∈S)
    (hP : C.parent u=some v) (y : X) (hy : y∈H) :
    μ u y=(C.parent v).elim (∑ w∈H,C.row v p w*C.row u (some w) y)
      (fun a=>∑ z∈H,μ a z*(∑ w∈H,C.row v (some z) w*C.row u (some w) y)) := by
  rw [hμ u hu y hy,hP]
  cases h : C.parent v with
  | none =>
    apply sum_congr rfl
    intro w hw
    rw [hμ v hv w hw,h]
    rfl
  | some a =>
    simp only [Option.elim_some]
    calc
      _ = ∑ w∈H,(∑ z∈H,μ a z*C.row v (some z) w)*C.row u (some w) y := by
        apply sum_congr rfl
        intro w hw
        rw [hμ v hv w hw,h]
        rfl
      _ = ∑ w∈H,∑ z∈H,μ a z*(C.row v (some z) w*C.row u (some w) y) := by
        simp only [sum_mul,mul_assoc]
      _ = _ := by rw [sum_comm]; simp [mul_sum]

theorem forest_chart_contract_keeps_marginals (C : ForestMarkedChart V X) (H : Finset X)
    (S : Finset V) (p : Option X) (μ : V→X→ℝ)
    (hμ : C.Marginals H S p μ) (u v : V) (hu : u∈S) (hv : v∈S)
    (hP : C.parent u=some v) :
    (C.contract H u v).Marginals H (S.erase v) p μ := by
  intro i hi y hy
  by_cases h : i=u
  · subst i
    simpa [ForestMarkedChart.contract] using
      forest_chart_contract_keeps_marginals_aux C H S p μ hμ u v hu hv hP y hy
  · simpa [ForestMarkedChart.contract,Function.update_of_ne h] using hμ i (mem_erase.mp hi).2 y hy
end
end JSP960.CriticalQuery.FixedSample
