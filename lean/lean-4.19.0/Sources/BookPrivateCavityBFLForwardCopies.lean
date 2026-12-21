module

public import RemovalTerminalLawEarlyTrackingBFLPrefix
@[expose] public section

namespace JSP960.BookPrivateCavity

def forwardCandidates {V : Type*} [DecidableEq V] {n : ℕ} (f : Fin n → V)
    (C : Finset V) : Finset V :=
  C \ Finset.univ.image f

def isForwardExtension {V : Type*} {n : ℕ} (f : Fin n → V)
    (C : Finset V) (g : Fin (n+1) → V) : Prop :=
  Fin.init g = f ∧ g (Fin.last n) ∈ C ∧ Function.Injective g

theorem forwardCandidates_card {V : Type*} [DecidableEq V] {n : ℕ}
    (f : Fin n → V) (C : Finset V) :
    C.card - n ≤ (forwardCandidates f C).card ∧
      (forwardCandidates f C).card ≤ C.card := by
  unfold forwardCandidates
  have hEq := Finset.card_sdiff_add_card_inter C (Finset.univ.image f)
  have hI : (C ∩ Finset.univ.image f).card ≤ n := by
    refine (Finset.card_le_card Finset.inter_subset_right).trans ?_
    simpa using (Finset.card_image_le (s := (Finset.univ : Finset (Fin n))) (f := f))
  omega

theorem forward_snoc_injective {V : Type*} {n : ℕ}
    (f : Fin n → V) (hf : Function.Injective f)
    (v : V) (hv : ∀ i, f i ≠ v) :
    Function.Injective (Fin.snoc (α := fun _ : Fin (n+1) => V) f v) := by
  intro i j
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => exact fun _ => rfl
    | cast j => simpa using fun h => (hv j h.symm).elim
  | cast i =>
    induction j using Fin.lastCases with
    | last => simpa using fun h => (hv i h).elim
    | cast j =>
      simp only [Fin.snoc_castSucc]
      exact fun h => congrArg Fin.castSucc (hf h)

def forwardExtensionEquiv {V : Type*} [DecidableEq V] {n : ℕ}
    (f : Fin n → V) (hf : Function.Injective f) (C : Finset V) :
    {v // v ∈ forwardCandidates f C} ≃
      {g // isForwardExtension f C g} where
  toFun z := ⟨Fin.snoc (α := fun _ : Fin (n+1) => V) f z.val, by
    obtain ⟨hv,hn⟩ := Finset.mem_sdiff.mp z.property
    refine ⟨?_,by simpa using hv,forward_snoc_injective f hf z.val ?_⟩
    · funext i
      exact Fin.snoc_castSucc _ _ _
    · intro i hi
      exact hn (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi⟩)⟩
  invFun z := ⟨z.val (Fin.last n), by
    obtain ⟨ha,hb,hc⟩ := z.property
    refine Finset.mem_sdiff.mpr ⟨hb,?_⟩
    intro h
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
    have hi' := (congrFun ha i).trans hi
    have he : i.castSucc = Fin.last n := hc hi'
    have hval := congrArg Fin.val he
    simp at hval
    omega⟩
  left_inv z := by
    apply Subtype.ext
    change Fin.snoc (α := fun _ : Fin (n+1) => V) f z.val (Fin.last n) = z.val
    exact Fin.snoc_last _ _
  right_inv z := by
    apply Subtype.ext
    change Fin.snoc (α := fun _ : Fin (n+1) => V) f (z.val (Fin.last n)) = z.val
    exact (congrArg (fun w => Fin.snoc (α := fun _ : Fin (n+1) => V) w (z.val (Fin.last n))) z.property.1.symm).trans (Fin.snoc_init_self _)

open JSP960.RemovalTerminalLaw JSP960.TerminalInvariants JSP960.RemovalProcess

noncomputable def ladderForwardCandidates (s : LadderState) (v : Option ℕ)
    {N : ℕ} (g : Graph) (f : Fin (s.last+1) → Fin N) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter (fun y =>
    canonicalEdge (bflVertex s f s.last) y.val ∈ g ∧
      ∀ x ∈ v, canonicalEdge (bflVertex s f x) y.val ∈ g)

/-- In the physical host, the last coordinate of a completion of a live
BFL prefix is exactly an unused vertex in its one/two-neighbour test. -/
theorem ladderAppend_fiber_iff (s : LadderState) (v : Option ℕ)
    (hs : LadderGood s) (hv : ∀ x ∈ v, x < s.last)
    (N : ℕ) (a b : Fin N) (g : Graph) (f : Fin (s.last+1) → Fin N)
    (hf : f ∈ liveRootedExtensions (bflEmbeddingRoster s hs.1 N a b) (bflTestEdges s) g)
    (u : Fin (s.last+1+1) → Fin N)
    (hu : Fin.init u = f) :
    u ∈ liveRootedExtensions
      (bflEmbeddingRoster (ladderAppend s v) (by have := hs.1; change 1 ≤ s.last+1; omega) N a b)
      (bflTestEdges (ladderAppend s v)) g ↔
    isForwardExtension f (ladderForwardCandidates s v g f) u := by
  classical
  have hs' : 1 ≤ s.last+1 := by omega
  let t := ladderAppend s v
  have htr : 1 ≤ t.last := hs'
  have hb' (i : ℕ) (hi : i ≤ s.last) : bflVertex t u i = bflVertex s f i := by
    have harg := congrFun hu (⟨i,by omega⟩ : Fin (s.last+1))
    unfold bflVertex
    rw [dite_eq_left (by change i < s.last+1+1; omega),dite_eq_left (by omega)]
    exact congrArg Fin.val harg
  have hl : bflVertex t u (s.last+1) = (u (Fin.last (s.last+1))).val := by
    unfold bflVertex
    rw [dite_eq_left (by change s.last+1 < s.last+1+1; omega)]
    rfl
  have hmem := (bflRootedCopies_mem_iff s hs.1 N a b g f).mp hf
  have h0 : u (⟨0,by omega⟩ : Fin (s.last+1+1)) = a :=
    (congrFun hu (⟨0,by omega⟩ : Fin (s.last+1))).trans hmem.2.1
  have h1 : u (⟨1,by have := hs.1; omega⟩ : Fin (s.last+1+1)) = b :=
    (congrFun hu (⟨1,by have := hs.1; omega⟩ : Fin (s.last+1))).trans hmem.2.2.1
  change (show Fin (t.last+1) → Fin N from u) ∈
    liveRootedExtensions (bflEmbeddingRoster t htr N a b) (bflTestEdges t) g ↔ _
  rw [bflRootedCopies_mem_iff t htr N a b g (show Fin (t.last+1) → Fin N from u)]
  have hA (e : Edge) (he : e ∈ s.edges) :
      canonicalEdge (bflVertex t u e.1) (bflVertex t u e.2) ∈ g := by
    rw [hb' _ ((hs.2.1 e he).1.le.trans (hs.2.1 e he).2), hb' _ (hs.2.1 e he).2]
    exact hmem.2.2.2 e he
  unfold isForwardExtension ladderForwardCandidates
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hi,_,_,hed⟩
    refine ⟨hu,⟨?_,?_⟩,hi⟩
    · rw [← hb' _ le_rfl, ← hl]
      apply hed (s.last,s.last+1)
      cases v with
      | none => exact Finset.mem_insert_self _ _
      | some y => exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · intro x hx
      rw [← hb' _ (hv x hx).le, ← hl]
      apply hed (x,s.last+1)
      cases v with
      | none => simp at hx
      | some y =>
        have he : y = x := by simpa using hx
        subst y
        exact Finset.mem_insert_self _ _
  · rintro ⟨_,⟨hp,ho⟩,hi⟩
    refine ⟨hi,h0,h1,?_⟩
    have hP : canonicalEdge (bflVertex t u s.last) (bflVertex t u (s.last+1)) ∈ g := by
      simpa only [hb' _ le_rfl,hl] using hp
    intro e he
    cases v with
    | none =>
      rcases Finset.mem_insert.mp (show e ∈ insert _ _ from he) with rfl | he
      · exact hP
      · exact hA e he
    | some x =>
      rcases Finset.mem_insert.mp (show e ∈ insert _ _ from he) with rfl | he
      · have hx : x ∈ some x := by simp
        change canonicalEdge (bflVertex t u x) (bflVertex t u (s.last+1)) ∈ g
        simpa only [hb' _ (hv x hx).le,hl] using ho x hx
      · rcases Finset.mem_insert.mp he with rfl | he
        · exact hP
        · exact hA e he

end JSP960.BookPrivateCavity

