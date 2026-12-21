module

public import ZigzagSequentialRepair
@[expose] public section

/-! Conditional on all fresh bits, a candidate for an added edge can
survive the earlier actual decisions only if its earlier fresh bits
are absent. The candidate's remaining edge requirement is then fixed. -/
open Finset
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

variable {n b : ℕ}

def bitsOn (todo : List (Edge n)) (fresh : Edge n → Bool) : Fin todo.length → Bool :=
  fun i => fresh todo[i]

private theorem bitsOn_head (e : Edge n) (todo : List (Edge n)) (fresh : Edge n → Bool) :
    bitsOn (e::todo) fresh 0 = fresh e := rfl

private theorem bitsOn_tail (e : Edge n) (todo : List (Edge n)) (fresh : Edge n → Bool) :
    Fin.tail (bitsOn (e::todo) fresh) = bitsOn todo fresh := by
  funext i
  rfl

def freshPresent (pre : List (Edge n)) (fresh : Edge n → Bool) : ER.Edges n :=
  pre.toFinset.filter fun e => fresh e = true

def prefixBound (Y : Finset (Label n b)) (pre : List (Edge n)) (P A : ER.Edges n)
    (e : Edge n) (fresh : Edge n → Bool) : ℝ :=
  ∑ B ∈ candidates Y (P ∪ freshPresent pre fresh) e,
    1 / (2:ℝ)^(required Y (P ∪ A ∪ pre.toFinset) e B).card

private theorem prefixBound_nonneg (Y : Finset (Label n b)) (pre : List (Edge n)) (P A : ER.Edges n)
    (e : Edge n) (fresh : Edge n → Bool) : 0 ≤ prefixBound Y pre P A e fresh :=
  sum_nonneg fun _ _ => by positivity

private theorem prefixBound_nil (Y : Finset (Label n b)) (P A : ER.Edges n)
    (e : Edge n) (fresh : Edge n → Bool) :
    prefixBound Y [] P A e fresh =
      ∑ B ∈ candidates Y P e, 1 / (2:ℝ)^(required Y A e B).card := by
  simp only [prefixBound, freshPresent, List.toFinset_nil, filter_empty, union_empty]
  refine sum_congr rfl fun B hB => ?_
  have dis := (mem_filter.mp hB).2.2.2
  have eq : required Y (P ∪ A) e B = required Y A e B := by
    ext f
    simp only [required, mem_sdiff, mem_union]
    exact ⟨fun h => ⟨h.1,by tauto⟩, fun h =>
      have no := fun hp : f ∈ P => disjoint_left.mp dis hp h.1
      ⟨h.1,by tauto⟩⟩
  rw [eq]

private theorem prefixBound_mono {Y : Finset (Label n b)} {pre post : List (Edge n)}
    {P A P' A' : ER.Edges n} {e : Edge n} {fresh : Edge n → Bool}
    (known : P ∪ A ∪ pre.toFinset = P' ∪ A' ∪ post.toFinset)
    (present : P ∪ freshPresent pre fresh ⊆ P' ∪ freshPresent post fresh) :
    prefixBound Y post P' A' e fresh ≤ prefixBound Y pre P A e fresh := by
  unfold prefixBound
  rw [← known]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
  intro B hB
  obtain ⟨_,ny,hit,dis⟩ := mem_filter.mp hB
  exact mem_filter.mpr ⟨mem_univ _,ny,hit,dis.mono_left present⟩

private theorem prefix_true_le (Y : Finset (Label n b)) (pre : List (Edge n)) (P A : ER.Edges n)
    (e f : Edge n) (fresh : Edge n → Bool) :
    prefixBound Y pre (insert f P) A e fresh ≤ prefixBound Y (f::pre) P A e fresh := by
  apply prefixBound_mono
  · ext z
    simp only [List.toFinset_cons, mem_insert, mem_union]
    tauto
  · intro z hz
    simp only [freshPresent, List.toFinset_cons, mem_union, mem_insert, mem_filter] at hz ⊢
    tauto

private theorem prefix_false_le (Y : Finset (Label n b)) (pre : List (Edge n)) (P A : ER.Edges n)
    (e f : Edge n) (fresh : Edge n → Bool) (hf : fresh f = false) :
    prefixBound Y pre P (insert f A) e fresh ≤ prefixBound Y (f::pre) P A e fresh := by
  apply prefixBound_mono
  · ext z
    simp only [List.toFinset_cons, mem_insert, mem_union]
    tauto
  · intro z hz
    simp only [freshPresent, List.toFinset_cons, mem_union, mem_insert, mem_filter] at hz ⊢
    rcases hz with hp | ⟨eq|hp,ht⟩
    · exact Or.inl hp
    · subst z
      simp [hf] at ht
    · exact Or.inr ⟨hp, ht⟩

private def addedMass (Y : Finset (Label n b)) (todo : List (Edge n)) (P A : ER.Edges n)
    (e : Edge n) (fresh : Edge n → Bool) : ℝ :=
  ∑ G, if e ∈ G.val then jointMass Y todo P A (bitsOn todo fresh) G else 0

private theorem addedMass_empty (Y : Finset (Label n b)) (todo : List (Edge n)) (P A : ER.Edges n)
    (e : Edge n) (fresh : Edge n → Bool) (empty : ¬ (completions Y P A).Nonempty) :
    addedMass Y todo P A e fresh = 0 := by
  unfold addedMass
  refine sum_eq_zero fun G _ => ?_
  rw [jointMass_zero Y _ _ _ _ G (fun h => empty ⟨G,h⟩)]
  split <;> rfl

private theorem addedMass_step (Y : Finset (Label n b)) (todo : List (Edge n)) (P A : ER.Edges n)
    (e f : Edge n) (fresh : Edge n → Bool) :
    addedMass Y (f::todo) P A e fresh =
      stepMass (threshold Y P A f) (fresh f) true * addedMass Y todo (insert f P) A e fresh +
        stepMass (threshold Y P A f) (fresh f) false * addedMass Y todo P (insert f A) e fresh := by
  unfold addedMass
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun G _ => ?_
  by_cases h : e ∈ G.val
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h, jointMass, bitsOn_head, bitsOn_tail]
    by_cases hf : f ∈ G.val
    · have off : G ∉ completions Y P (insert f A) := by
        rw [← miss_eq]
        exact fun g => (mem_filter.mp g).2 hf
      rw [ite_eq_left hf, jointMass_zero _ _ _ _ _ _ off, mul_zero, add_zero]
    · have off : G ∉ completions Y (insert f P) A := by
        rw [← hit_eq]
        exact fun g => hf (mem_filter.mp g).2
      rw [ite_eq_right hf, jointMass_zero _ _ _ _ _ _ off, mul_zero, zero_add]
  · simp [h]

private theorem addedMass_le_prefix (Y : Finset (Label n b)) (pre post : List (Edge n))
    (P A : ER.Edges n) (e : Edge n) (fresh : Edge n → Bool) (he : fresh e = false)
    (free : FreeEdges Y (pre ++ e::post) P A) :
    addedMass Y (pre ++ e::post) P A e fresh ≤
      (1/2:ℝ)^(pre ++ e::post).length * prefixBound Y pre P A e fresh := by
  induction pre generalizing P A with
  | nil =>
    change addedMass Y (e::post) P A e fresh ≤ _
    rw [prefixBound_nil]
    by_cases alive : (completions Y P A).Nonempty
    · have add := next_add_probability_le Y post P A e free (bitsOn (e::post) fresh) he alive
      exact (mul_comm _ _).le.trans' ((div_le_iff₀ (by positivity)).mp add)
    · rw [addedMass_empty Y _ _ _ _ _ alive]
      exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => by positivity)
  | cons f pre ih =>
    change addedMass Y (f::(pre ++ e::post)) P A e fresh ≤ _
    by_cases alive : (completions Y P A).Nonempty
    · obtain ⟨hf,hP,hA,hY⟩ := free.2 f List.mem_cons_self
      obtain ⟨L,R⟩ := free_tail free
      obtain ⟨lo,hi⟩ := threshold_bounds Y P A f hf hP hA hY alive
      let a := stepMass (threshold Y P A f) (fresh f) true
      let d := stepMass (threshold Y P A f) (fresh f) false
      let M := (1/2:ℝ)^(pre ++ e::post).length * prefixBound Y (f::pre) P A e fresh
      have a_nonneg : 0 ≤ a := by
        cases h : fresh f <;> simp [a,stepMass,h]
        linarith
      have d_nonneg : 0 ≤ d := by
        cases h : fresh f <;> simp [d,stepMass,h]
        linarith
      have sum : a+d = 1/2 := by
        cases h : fresh f <;> simp [a,d,stepMass,h]
        ring
      have l : a * addedMass Y (pre ++ e::post) (insert f P) A e fresh ≤ a*M :=
        mul_le_mul_of_nonneg_left ((ih _ _ L).trans (mul_le_mul_of_nonneg_left
          (prefix_true_le Y pre P A e f fresh) (by positivity))) a_nonneg
      have r : d * addedMass Y (pre ++ e::post) P (insert f A) e fresh ≤ d*M := by
        cases h : fresh f
        · exact mul_le_mul_of_nonneg_left ((ih _ _ R).trans (mul_le_mul_of_nonneg_left
            (prefix_false_le Y pre P A e f fresh h) (by positivity))) d_nonneg
        · simp [d,stepMass,h]
      rw [addedMass_step]
      change a*_ + d*_ ≤ (1/2:ℝ)^((pre ++ e::post).length+1) * _
      refine (add_le_add l r).trans_eq ?_
      rw [← add_mul, sum, pow_succ]
      unfold M
      ring
    · rw [addedMass_empty Y _ _ _ _ _ alive]
      exact mul_nonneg (by positivity) (prefixBound_nonneg Y _ _ _ _ _)

theorem add_probability_le_prefix (Y : Finset (Label n b)) (pre post : List (Edge n))
    (P A : ER.Edges n) (e : Edge n) (fresh : Edge n → Bool) (he : fresh e = false)
    (free : FreeEdges Y (pre ++ e::post) P A) :
    (∑ G, if e ∈ G.val then jointMass Y (pre ++ e::post) P A
      (bitsOn (pre ++ e::post) fresh) G else 0) / (1/2:ℝ)^(pre ++ e::post).length ≤
      prefixBound Y pre P A e fresh := by
  apply (div_le_iff₀ (by positivity)).mpr
  rw [mul_comm]
  exact addedMass_le_prefix Y pre post P A e fresh he free

end Response.Zigzag.Replica.FibreRepair
