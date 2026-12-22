module

public import TrueFourCycleSignedMeasurableTransfer
@[expose] public section

/-! The diagnostic stops *before* the first conflicting read. Therefore
both first-read compilations have exactly the same stopped mass, even
on histories which would have a conflict if continued. The mismatched
raw coordinate is not exposed by the diagnostic. -/
namespace JSP960.TrueFourCycle
open JSP960.BookSingleSurvival JSP960.BookJointSurvival.FirstRead MeasureTheory
noncomputable section

variable {O K V A : Type*} [DecidableEq O] [DecidableEq K]

def stopBeforeConflict (kind : O → K) : Seen O K → Program O V A → Program O V (A ⊕ (O × O))
  | _, .stop a => .stop (.inl a)
  | s, .ask o cont =>
    match s (kind o) with
    | none => .ask o fun v => stopBeforeConflict kind (remember s (kind o) o) (cont v)
    | some p => if p = o then .ask o fun v => stopBeforeConflict kind s (cont v)
      else .stop (.inr (p,o))

omit [DecidableEq O] in
private theorem consistent_cons (kind : O → K) (s s' : Seen O K)
    (o : O) (xs : List O) (hHead : ∀ p, s (kind o) = some p → p = o)
    (hreg : s' (kind o) = some o) (hNext : ∀ k, k ≠ kind o → s' k = s k)
    (hC : CompatibleReads kind s' xs) (hN : NoConflict kind xs) :
    CompatibleReads kind s (o::xs) ∧ NoConflict kind (o::xs) := by
  have headTail (p : O) (hp : p ∈ xs) (he : kind p = kind o) : o = p :=
    hC p hp o (he.symm ▸ hreg)
  constructor
  · intro p hp q hq
    rcases List.mem_cons.mp hp with rfl| hp
    · exact hHead q hq
    · by_cases he : kind p = kind o
      · have hEq := headTail p hp he
        exact (hHead q (by rwa [he] at hq)).trans hEq
      · exact hC p hp q (by rwa [hNext _ he])
  · intro p hp q hq he
    rcases List.mem_cons.mp hp with hpo| hp
    · subst p
      rcases List.mem_cons.mp hq with hqo| hq
      · exact hqo.symm
      · exact headTail q hq he.symm
    · rcases List.mem_cons.mp hq with hqo| hq
      · subst q
        exact (headTail p hp he).symm
      · exact hN p hp q hq he

theorem stopped_read_consistent (kind : O → K) (P : Program O V A)
    (s : Seen O K) (get : O → V) :
    CompatibleReads kind s ((stopBeforeConflict kind s P).run get).1 ∧
      NoConflict kind ((stopBeforeConflict kind s P).run get).1 := by
  induction P generalizing s with
  | stop a => simp [stopBeforeConflict,Program.run,CompatibleReads,NoConflict]
  | ask o cont ih =>
    cases hs : s (kind o) with
    | none =>
      simp only [stopBeforeConflict,hs,Program.run]
      let s' := remember s (kind o) o
      obtain ⟨hC,hN⟩ := ih (get o) s'
      exact consistent_cons kind s s' o _
        (fun p h => by rw [hs] at h; contradiction)
        (remember_here s _ _) (fun _ h => remember_else h s o) hC hN
    | some p =>
      by_cases h : p = o
      · subst p
        simp only [stopBeforeConflict,hs,ite_true,Program.run]
        obtain ⟨hC,hN⟩ := ih (get o) s
        exact consistent_cons kind s s o _
          (fun q h => (Option.some.inj (hs.symm.trans h)).symm) hs (fun _ _ => rfl) hC hN
      · simp [stopBeforeConflict,hs,h,Program.run,CompatibleReads,NoConflict]

theorem stopped_reads_prefix (kind : O → K) (P : Program O V A)
    (s : Seen O K) (get : O → V) :
    ((stopBeforeConflict kind s P).run get).1 <+: (P.run get).1 := by
  induction P generalizing s with
  | stop a => simp [stopBeforeConflict,Program.run]
  | ask o cont ih =>
    cases hs : s (kind o) with
    | none =>
      simpa only [stopBeforeConflict,hs,Program.run,List.prefix_cons_inj] using
        ih (get o) (remember s (kind o) o)
    | some p =>
      by_cases h : p = o
      · simpa only [stopBeforeConflict,hs,h,ite_true,Program.run,List.prefix_cons_inj] using ih (get o) s
      · simp [stopBeforeConflict,hs,h,Program.run]

theorem stopped_conflict_next_read (kind : O → K) (P : Program O V A)
    (s : Seen O K) (get : O → V) (p o : O)
    (hValid : ∀ k q, s k = some q → kind q = k)
    (h : ((stopBeforeConflict kind s P).run get).2 = .inr (p,o)) :
    kind p = kind o ∧ p ≠ o ∧
      ((stopBeforeConflict kind s P).run get).1 ++ [o] <+: (P.run get).1 := by
  have hGen : (∀ k q, s k = some q → kind q = k) →
      kind p = kind o ∧ p ≠ o ∧
        ((stopBeforeConflict kind s P).run get).1 ++ [o] <+: (P.run get).1 := by
    intro hS
    induction P generalizing s with
    | stop a => simp [stopBeforeConflict,Program.run] at h
    | ask q cont ih =>
      cases hs : s (kind q) with
      | none =>
        simp only [stopBeforeConflict,hs,Program.run] at h ⊢
        have hS' : ∀ k w, remember s (kind q) q k = some w → kind w = k := by
          intro k w hw
          by_cases hk : k = kind q
          · subst k
            have hW : q = w := by simpa only [remember_here,Option.some.injEq] using hw
            exact congrArg kind hW.symm
          · exact hS _ _ (by rwa [remember_else hk] at hw)
        obtain ⟨hType,hNe,hPref⟩ := ih (get q) _ hS' h hS'
        exact ⟨hType,hNe,by simpa only [List.cons_append,List.prefix_cons_inj] using hPref⟩
      | some b =>
        by_cases hb : b = q
        · simp only [stopBeforeConflict,hs,hb,ite_true,Program.run] at h ⊢
          obtain ⟨hType,hNe,hPref⟩ := ih (get q) s hS h hS
          exact ⟨hType,hNe,by simpa only [List.cons_append,List.prefix_cons_inj] using hPref⟩
        · simp only [stopBeforeConflict,hs,hb,ite_false,Program.run,Sum.inr.injEq,Prod.mk.injEq] at h
          obtain ⟨rfl,rfl⟩ := h
          exact ⟨hS _ _ hs,hb,by simp [stopBeforeConflict,hs,hb,Program.run]⟩
  exact hGen hValid

/-- Use this on the frozen off-core program, so the deterministic pins
are never erroneously counted as conflicting private coordinates. -/
theorem continuous_stopped_conflict_exact
    {O K A : Type*} [DecidableEq O] [DecidableEq K] [Fintype O] [Fintype K] [Countable A]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (kind : O → K) (P : Program O ℝ A)
    (score : List O × (A ⊕ (O × O)) → ℝ)
    (hPhysical : MeasurableFibers (fun x : Tape O K ℝ =>
      ((stopBeforeConflict kind (fun _ => none) P).run (fun o => x (.inr (kind o)))).1))
    (hLogical : MeasurableFibers (fun x : Tape O K ℝ =>
      (stopBeforeConflict kind (fun _ => none) P).run (fun o => x (.inl o)))) :
    (∫ x : Tape O K ℝ, score ((stopBeforeConflict kind (fun _ => none) P).run (fun o => x (.inr (kind o))))
      ∂(PriorityClockLaw.clockMeasure μ)) =
    (∫ x : Tape O K ℝ, score ((stopBeforeConflict kind (fun _ => none) P).run (fun o => x (.inl o)))
      ∂(PriorityClockLaw.clockMeasure μ)) := by
  let C := stopBeforeConflict kind (fun _ => none) P
  have h := continuous_signed_exact_of_measurable_fibers μ kind C score hPhysical hLogical
  simpa only [physicalSigned,logicalSigned,C,
    (stopped_read_consistent kind P (fun _ => none) _).2,ite_true] using h

end
end JSP960.TrueFourCycle
