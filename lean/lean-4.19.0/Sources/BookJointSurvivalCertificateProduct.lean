module

public import BookJointSurvivalBanPrune
@[expose] public section

/-! Fixed-certificate probability factorization. Distinct physical
read supports give a product upper bound after resetting each assay
to its own private occurrence block. -/

namespace JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Eager
open FirstRead MeasureTheory
open scoped BigOperators
variable {O C K : Type*}

theorem physically_unique_reads {xs : List (Action C O)} (kind : O → K)
    (hN : xs.Nodup)
    (hOwner : ∀ c o d p, Action.read c o ∈ xs → Action.read d p ∈ xs →
      kind o = kind p → c = d ∧ o = p) :
    ((reads xs).map kind).Nodup := by
  induction xs with
  | nil => simp [reads]
  | cons a xs ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp hN
    have hT := ih ht (fun c o d p hc hd => hOwner c o d p
      (List.mem_cons_of_mem _ hc) (List.mem_cons_of_mem _ hd))
    cases a with
    | invoke c o => exact hT
    | read c o =>
      simp only [reads_read,List.map_cons]
      apply List.nodup_cons.mpr
      refine ⟨?_,hT⟩
      intro hm
      obtain ⟨p,hp,hK⟩ := List.mem_map.mp hm
      obtain ⟨d,hd⟩ := mem_reads_iff.mp hp
      obtain ⟨rfl,rfl⟩ := hOwner c o d p List.mem_cons_self (List.mem_cons_of_mem _ hd) hK.symm
      exact hn hd

theorem transferred_noConflict {O₁ O₂ K : Type*} (k₁ : O₁ → K) (k₂ : O₂ → K)
    {xs : List O₁} {ys : List O₂}
    (hN : (xs.map k₁).Nodup) (hPerm : (xs.map k₁).Perm (ys.map k₂)) :
    NoConflict k₂ ys := by
  have hN' := hPerm.nodup_iff.mp hN
  exact (List.nodup_map_iff_inj_on (hN'.of_map _)).mp hN'

theorem combinedChecks_read_source {J V : Type*} {O : J → Type*}
    (program : (j : J) → Program (O j) V Bool) (checks : List J) (get : (Σ j, O j) → V)
    {o : Σ j, O j} (h : o ∈ ((combinedChecks program checks).run get).1) :
    o.1 ∈ checks ∧ o.2 ∈ ((program o.1).run (fun z => get ⟨o.1,z⟩)).1 := by
  induction checks with
  | nil => simp [combinedChecks,Program.run] at h
  | cons j js ih =>
    let g := fun z : O j => get ⟨j,z⟩
    have hre : ((readdress (Sigma.mk j) (program j)).run get) =
        (((program j).run g).1.map (Sigma.mk j),((program j).run g).2) :=
      run_readdress _ _ _
    simp only [combinedChecks,run_bind,hre] at h
    cases hp : ((program j).run g).2
    · simp only [hp,Bool.false_eq_true,ite_false,Program.run,List.append_nil] at h
      obtain ⟨o,ho,rfl⟩ := List.mem_map.mp h
      exact ⟨List.mem_cons_self,ho⟩
    · simp only [hp,ite_true,List.mem_append] at h
      rcases h with h | h
      · obtain ⟨o,ho,rfl⟩ := List.mem_map.mp h
        exact ⟨List.mem_cons_self,ho⟩
      · have he := ih h
        exact ⟨List.mem_cons_of_mem _ he.1,he.2⟩

/-- A fixed replay certificate need not assume event measurability or
independence inside the genuine process. Its actual/extracted physical
word condition is sufficient for the full product bound. -/
theorem fixed_assay_certificate_clock_bound {J K : Type*} [Fintype J] [Fintype K] [DecidableEq K]
    {Addr : J → Type*} [∀ j, Fintype (Addr j)] [DecidableEq (Σ j, Addr j)]
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (program : (j : J) → Program (Addr j) ℝ Bool) (checks : List J) (hAll : ∀ j, j ∈ checks)
    (kind : (Σ j, Addr j) → K)
    (conforming : Set (Tape (Σ j, Addr j) K ℝ))
    (hT : ∀ j, MeasurableFibers (fun (x : Tape (Σ j, Addr j) K ℝ) =>
      (program j).run (fun c => x (.inr (kind ⟨j,c⟩)))))
    (hP : ∀ j, MeasurableFibers (fun (x : Addr j → ℝ) => (program j).run x))
    (hTrue : ∀ x ∈ conforming, ∀ j,
      ((program j).run (fun c => x (.inr (kind ⟨j,c⟩)))).2 = true)
    (hWords : ∀ x ∈ conforming,
      let words := fun j => (((program j).run (fun c => x (.inr (kind ⟨j,c⟩)))).1).map
        (fun c => kind ⟨j,c⟩)
      (∀ j, (words j).Nodup) ∧
        ∀ j k, j ≠ k → (words j).Disjoint (words k)) :
    PriorityClockLaw.clockMeasure μ conforming ≤
      ∏ j, PriorityClockLaw.clockMeasure μ {x : Addr j → ℝ | ((program j).run x).2 = true} := by
  apply genuine_required_assays_le_product μ program checks hAll kind conforming hT hP hTrue
  intro x hx a ha b hb he
  let read := fun z => x (.inr (kind z))
  change a ∈ ((combinedChecks program checks).run read).1 at ha
  change b ∈ ((combinedChecks program checks).run read).1 at hb
  have hA := (combinedChecks_read_source program checks read ha).2
  have hB := (combinedChecks_read_source program checks read hb).2
  let words := fun j => (((program j).run (fun c => x (.inr (kind ⟨j,c⟩)))).1).map
    (fun c => kind ⟨j,c⟩)
  have hW : (∀ j, (words j).Nodup) ∧ ∀ j k, j ≠ k → (words j).Disjoint (words k) := hWords x hx
  obtain ⟨i,a⟩ := a
  obtain ⟨j,b⟩ := b
  have hij : i = j := by
    by_contra hn
    exact (List.disjoint_left.mp (hW.2 i j hn)) (List.mem_map_of_mem hA) (he.symm ▸ List.mem_map_of_mem hB)
  subst j
  have hU := hW.1 i
  have hInj := (List.nodup_map_iff_inj_on (hU.of_map _)).mp hU
  exact congrArg (Sigma.mk i) (hInj a hA b hB he)

end JSP960.BookJointSurvival.Timeline
