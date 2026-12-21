module

public import Response.Cube.Evaluation
public import Response.Cube.Selection
@[expose] public section

namespace Response.Cube
open Finset
variable {d : ℕ}
abbrev Pairs (d : ℕ) := Finset (Finset (Fin d))
abbrev Invariant (d : ℕ) := Region d → Finset (Edge d) → Pairs d → Prop

/-- The transcript after an active failure can take several values.
Refinement does not spend a trial. -/
inductive Refinement (P : Region d → Prop) : Region d → Prop where
  | leaf {T} (h : P T) : Refinement P T
  | cut {T} (A : Region d)
      (yes : Refinement P (fun ω => T ω ∧ A ω))
      (no : Refinement P (fun ω => T ω ∧ ¬A ω)) : Refinement P T

theorem refine_search {P : Region d → Prop} {T : Region d} {S : Sampling d}
    {F : Region d} {τ b : ℝ} {N n k : ℕ} (h : Refinement P T)
    (f : ∀ A, P A → Search S F τ b N n k A) : Search S F τ b N n k T := by
  induction h with
  | leaf a => exact f _ a
  | cut A _ _ ih ik => exact .cut A ih ik

def charges (o : Vertex d) (I : Finset (Fin d)) (K : Finset (Edge d)) :
    K → Finset (Fin d) := fun e => support o I e.val

/-- Label budget includes all raw successful reads. Since every
initialized row is itself a known positive label, this suffices to
bound distinct rows as well. -/
theorem choose_clean {o : Vertex d} {I : Finset (Fin d)} {K : Finset (Edge d)}
    {B H N L : ℕ} {Q : Pairs d} (hq : Q.card ≤ L) (hk : K.card ≤ B*N)
    (hs : ∀ e ∈ K, (support o I e).card ≤ 3)
    (cap : L + B*N*3 + (B*N*3 / (H+1)) * I.card < I.card.choose 2) :
    ∃ i ∈ I, ∃ j ∈ I, i ≠ j ∧ ({i,j} : Finset (Fin d)) ∉ Q ∧ clean o I i j K ∧
      charge (charges o I K) i ≤ H ∧ charge (charges o I K) j ≤ H := by
  have c : Fintype.card K * 3 ≤ B*N*3 := by simpa using Nat.mul_le_mul_right 3 hk
  have l := lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add hq c)
    (Nat.mul_le_mul_right I.card (Nat.div_le_div_right (c:=H+1) c))) cap
  obtain ⟨p,hp,hq,hgood,cleaned⟩ :=
    clean_pair (charges o I K) I H Q (fun e => hs _ e.property) l
  obtain ⟨sub,h2⟩ := mem_powersetCard.mp hp
  obtain ⟨i,j,ne,rfl⟩ := card_eq_two.mp h2
  exact ⟨i,sub (by simp),j,sub (by simp),ne,hq,fun e he => cleaned ⟨e,he⟩,
    hgood _ (by simp),hgood _ (by simp)⟩

def activated (o : Vertex d) (i j : Fin d) (ω : Outcome d) := roots o i j ⊆ ω.2

/-- The remaining one-step task on a feasible history. A failed
activation preserves K. On an active failure K grows by at most B,
separately on each refined transcript. -/
def LocalStep (S : Sampling d) (o : Vertex d) (I : Finset (Fin d)) (τ b : ℝ)
    (B H : ℕ) (J : Invariant d) : Prop :=
  ∀ T K Q, J T K Q → 0 < mass S T →
  ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ({i,j} : Finset (Fin d)) ∉ Q →
    clean o I i j K → charge (charges o I K) i ≤ H → charge (charges o I K) j ≤ H →
    ∃ (win : Region d) (a s : ℝ), RootTrial d τ b a s ∧
      mass S (fun ω => T ω ∧ activated o i j ω) = mass S T * a ∧
      mass S (fun ω => (T ω ∧ activated o i j ω) ∧ win ω) = mass S T * s ∧
      (∀ ω, T ω → activated o i j ω → win ω →
        ∀ e ∈ roots o i j, ∃ n, verifies (normalized ω) n e true) ∧
      J (fun ω => T ω ∧ ¬activated o i j ω) K (insert {i,j} Q) ∧
      Refinement (fun A => ∃ K', K ⊆ K' ∧ K'.card ≤ K.card+B ∧ J A K' (insert {i,j} Q))
        (fun ω => (T ω ∧ activated o i j ω) ∧ ¬ win ω)

theorem assemble {S : Sampling d} {o : Vertex d} {I : Finset (Fin d)}
    {τ b : ℝ} {B H N L : ℕ} {J : Invariant d}
    (hs : ∀ T K Q, J T K Q → ∀ e ∈ K, (support o I e).card ≤ 3)
    (step : LocalStep S o I τ b B H J)
    (cap : L + B*N*3 + (B*N*3 / (H+1)) * I.card < I.card.choose 2)
    {n k : ℕ} {T : Region d} {K : Finset (Edge d)} {Q : Pairs d}
    (ok : J T K Q) (budget : K.card ≤ B*k) (counted : Q.card + n ≤ L) :
    Search S (miss o I) τ b N n k T := by
  induction n generalizing k T K Q with
  | zero => exact .done _ _
  | succ n ih =>
    by_cases hz : mass S T = 0
    · exact .null _ _ _ hz
    by_cases over : N < k
    · exact .over _ _ _ over
    have hk := budget.trans (Nat.mul_le_mul_left B (le_of_not_gt over))
    obtain ⟨i,hi,j,hj,ne,unused,cleaned,ci,cj⟩ :=
      choose_clean (Q:=Q) (by omega) hk (hs _ _ _ ok) cap
    obtain ⟨win,a,s,hroot,act,won,cert,no,active⟩ :=
      step T K Q ok (lt_of_le_of_ne (mass_nonneg S T) (Ne.symm hz))
        i hi j hj ne unused cleaned ci cj
    have count : (insert ({i,j} : Finset (Fin d)) Q).card + n ≤ L := by
      rw [card_insert_of_notMem unused]
      omega
    apply Search.step (activated o i j) win a s hroot act won
    · intro ω ht ha hw
      exact pair_excludes hi hj ne ha (cert ω ht ha hw)
    · exact ih no budget count
    · apply refine_search active
      rintro A ⟨K',_,hK,hJ⟩
      exact ih hJ (hK.trans (by rw [Nat.mul_succ]; exact Nat.add_le_add_right budget _)) count

theorem search_of_local {S : Sampling d} {o : Vertex d} {I : Finset (Fin d)}
    {τ b : ℝ} {B H N L : ℕ} {J : Invariant d}
    (initial : J (inactiveStar o I) ∅ ∅)
    (hs : ∀ T K Q, J T K Q → ∀ e ∈ K, (support o I e).card ≤ 3)
    (step : LocalStep S o I τ b B H J)
    (cap : L + B*N*3 + (B*N*3 / (H+1)) * I.card < I.card.choose 2) :
    Search S (miss o I) τ b N L 0 (inactiveStar o I) :=
  assemble hs step cap initial (by simp) (by simp)

end Response.Cube
