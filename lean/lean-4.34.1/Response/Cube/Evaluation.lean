module

public import Response.Cube.Roots
public import Response.Cube.Factors
@[expose] public section
open Finset
namespace Response.Cube
variable {d : ℕ}

theorem free_iff (s : Finset (Edge d)) :
    Free s ↔ ∀ F, isSquare F → ¬ F ⊆ s := by
  constructor
  · intro h F hf hF
    obtain ⟨x,i,k,hk,rfl⟩ := hf
    exact h x i k hk.symm (hF (by simp [square]))
      (hF (by simp [square,children])) (hF (by simp [square,children]))
      (hF (by simp [square,children]))
  · intro h x i k ne a b c e
    exact h (square x i k) ⟨x,i,k,ne.symm,rfl⟩ (by simp [square,children,insert_subset_iff,a,b,c,e])

theorem edge_base (e : Edge d) : side e.val.2 e.val.1 = e := by
  rcases e with ⟨⟨i,x⟩,h⟩
  apply Subtype.ext
  change x i = false at h
  simp [side,← h]

def others (e : Edge d) (k : Fin d) := children e.val.2 e.val.1 k

theorem available {s : Finset (Edge d)} (hs : Free s) (e : Edge d) :
    Free (insert e s) ↔ ∀ k ≠ e.val.1, ¬others e k ⊆ s := by
  rw [free_iff]
  constructor
  · intro h k ne sub
    apply h (square e.val.2 e.val.1 k) ⟨_,_,_,ne,rfl⟩
    rw [square,edge_base]
    exact insert_subset_insert e sub
  · intro h F hf sub
    by_cases he : e ∈ F
    · obtain ⟨k,hk,rfl⟩ := square_at hf he
      apply h k hk
      intro a ha
      have neq : a ≠ e := by
        intro eq
        have ne := children_avoid e.val.2 hk
        rw [edge_base] at ne
        exact ne (eq ▸ ha)
      exact (mem_insert.mp (sub (mem_insert_of_mem ha))).resolve_left neq
    · apply (free_iff _).mp hs _ hf
      intro a ha
      exact (mem_insert.mp (sub ha)).resolve_left (fun eq => he (eq ▸ ha))

theorem fold_origins (s : Finset (Edge d)) (l : List (Edge d)) (e : Edge d)
    (he : e ∈ l.foldl step s) : e ∈ s ∨ e ∈ l := by
  induction l generalizing s with
  | nil => exact .inl he
  | cons a l ih =>
    rcases ih (step s a) he with h|h
    · unfold step at h
      split at h
      · rcases mem_insert.mp h with e'|e'
        · exact .inr (List.mem_cons.mpr (.inl e'))
        · exact .inl e'
      · exact .inl h
    · exact .inr (List.mem_cons.mpr (.inr h))

theorem prefix_mem {l r : List (Edge d)} (h : (l ++ r).Nodup) (e : Edge d) :
    e ∈ run l ↔ e ∈ l ∧ e ∈ run (l ++ r) := by
  rw [run,run,List.foldl_append]
  constructor
  · intro he
    exact ⟨(fold_origins _ _ _ he).resolve_left (notMem_empty _),subset_fold _ r he⟩
  · rintro ⟨hl,hr⟩
    exact (fold_origins _ _ _ hr).resolve_right (fun hr => (List.nodup_append.mp h).2.2 e hl e hr rfl)

theorem step_result (l r : List (Edge d)) (e : Edge d)
    (nd : (l ++ e :: r).Nodup) :
    e ∈ run (l ++ e :: r) ↔ ∀ k ≠ e.val.1, ¬others e k ⊆ run l := by
  rw [← available (free_run l)]
  have d0 := List.nodup_append.mp nd
  have he : e ∉ l := fun hl => d0.2.2 e hl e (by simp) rfl
  have hr : e ∉ r := (List.nodup_cons.mp d0.2.1).1
  have no : e ∉ run l := fun h =>
    he ((fold_origins _ _ _ h).resolve_left (notMem_empty _))
  rw [run,List.foldl_append,List.foldl_cons]
  constructor
  · intro h
    have h1 := (fold_origins _ _ _ h).resolve_right hr
    unfold step at h1
    split at h1
    · assumption
    · exact False.elim (no h1)
  · intro h
    apply subset_fold
    unfold step
    split
    · exact mem_insert_self _ _
    · contradiction

/-- A finite short-circuit transcript. A positive answer needs one
failed child per possible blocker. A negative answer only needs the
three positive children of one blocker. A later child needs no call. -/
def verifies (π : Order d) : ℕ → Edge d → Bool → Prop
  | 0, _, _ => False
  | n+1, e, true =>
    ∃ l r, schedule π = l ++ e :: r ∧
      ∀ k ≠ e.val.1, ∃ f ∈ others e k, f ∉ l ∨ (f ∈ l ∧ verifies π n f false)
  | n+1, e, false =>
    ∃ l r, schedule π = l ++ e :: r ∧
      ∃ k ≠ e.val.1, ∀ f ∈ others e k, f ∈ l ∧ verifies π n f true

theorem verifies_sound (π : Order d) (n : ℕ) (e : Edge d) :
    (verifies π n e true → e ∈ terminal π) ∧
    (verifies π n e false → e ∉ terminal π) := by
  induction n generalizing e with
  | zero => simp [verifies]
  | succ n ih =>
    constructor
    · intro h
      rw [verifies] at h
      obtain ⟨l,r,eq,tests⟩ := h
      have hd := nodup_schedule π
      rw [eq] at hd
      rw [terminal,eq,step_result l r e hd]
      intro k hk sub
      obtain ⟨f,hf,ans⟩ := tests k hk
      obtain ⟨early,yes⟩ := (prefix_mem hd f).mp (sub hf)
      rw [← eq] at yes
      exact ans.elim (fun h => h early) (fun h => (ih f).2 h.2 yes)
    · intro h
      rw [verifies] at h
      obtain ⟨l,r,eq,k,hk,tests⟩ := h
      have hd := nodup_schedule π
      rw [eq] at hd
      rw [terminal,eq,step_result l r e hd]
      intro accept
      apply accept k hk
      intro f hf
      obtain ⟨early,ans⟩ := tests f hf
      exact (prefix_mem hd f).mpr ⟨early,by rw [← eq]; exact (ih f).1 ans⟩

theorem verifies_complete (π : Order d) (n : ℕ) (e : Edge d) (l r : List (Edge d))
    (eq : schedule π = l ++ e :: r) (bound : l.length < n) :
    (e ∈ terminal π → verifies π n e true) ∧
    (e ∉ terminal π → verifies π n e false) := by
  induction n generalizing e l r with
  | zero => omega
  | succ n ih =>
    have hd := nodup_schedule π
    rw [eq] at hd
    have prev : ∀ f ∈ l, (f ∈ terminal π → verifies π n f true) ∧
        (f ∉ terminal π → verifies π n f false) := by
      intro f hf
      obtain ⟨s,t,he⟩ := List.append_of_mem hf
      apply ih f s (t ++ e :: r)
      · rw [eq,he,List.append_assoc,List.cons_append]
      · rw [he,List.length_append,List.length_cons] at bound
        omega
    have avail : e ∈ terminal π ↔ ∀ k ≠ e.val.1, ¬others e k ⊆ run l := by
      rw [terminal,eq,step_result _ _ _ hd]
    constructor
    · intro he
      rw [verifies]
      refine ⟨l,r,eq,?_⟩
      intro k hk
      obtain ⟨f,hf,nf⟩ := not_subset.mp (avail.mp he k hk)
      refine ⟨f,hf,?_⟩
      by_cases h : f ∈ l
      · refine .inr ⟨h,(prev f h).2 ?_⟩
        intro a
        exact nf ((prefix_mem hd f).mpr ⟨h,by rw [← eq]; exact a⟩)
      · exact .inl h
    · intro he
      rw [verifies]
      rw [avail] at he
      push Not at he
      obtain ⟨k,hk,sub⟩ := he
      refine ⟨l,r,eq,k,hk,?_⟩
      intro f hf
      obtain ⟨h,a⟩ := (prefix_mem hd f).mp (sub hf)
      rw [← eq] at a
      exact ⟨h,(prev f h).1 a⟩

theorem search_depth (π : Order d) (e : Edge d) :
    verifies π (schedule π).length e true ↔ e ∈ terminal π := by
  obtain ⟨l,r,eq⟩ := List.append_of_mem (mem_schedule π e)
  have h : l.length < (schedule π).length := by
    rw [eq,List.length_append,List.length_cons]
    omega
  exact ⟨(verifies_sound π _ e).1,(verifies_complete π _ e l r eq h).1⟩

/-- Positive evaluations at both active roots are a pointwise certificate
of the exclusion condition in Search.step. -/
theorem pair_excludes {ω : Outcome d} {x : Vertex d} {I : Finset (Fin d)}
    {i j : Fin d} (hi : i ∈ I) (hj : j ∈ I) (ne : i ≠ j)
    (active : roots x i j ⊆ ω.2)
    (yes : ∀ e ∈ roots x i j, ∃ n, verifies (normalized ω) n e true) :
    ¬miss x I ω := by
  have h : roots x i j ⊆ early ω := by
    intro e he
    obtain ⟨n,ev⟩ := yes e he
    exact mem_inter.mpr ⟨(verifies_sound (normalized ω) n e).1 ev,active he⟩
  exact fun m => m.2 i hi j hj ne (h (by simp [roots])) (h (by simp [roots]))

end Response.Cube
