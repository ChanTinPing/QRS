module

public import Response.QRS.FourCornersPrime
public import Response.QRS.FourCornersWords
@[expose] public section

/-!
# Original gates and a word retract give equivalent four-corner tests

A typed family of gate sections G supplies the one-step maps. F lists the
two-input gates after freezing the background, with their actual types.
Commuting a scalar test through all words is equivalent to checking the
projected tables on any nontrivial word retract. No minimum-rank hypothesis
is needed. With one Latin table on the retract, the test at a single prime
detects nontriviality of its universal additive group.
-/

namespace Response.QRS.Corner

variable {K I : Type*} [Field K] {E : I → Type*}
  {G : ∀ i j, (E j → E i) → Prop} {o : ∀ i, E i}
  {b : I} {A : Type*} {e : A → E b} {h : E b → A}

theorem Word.join {i j k : I} {u : E j → E i} {v : E k → E j}
    (hu : Word G i j u) (hv : Word G j k v) : Word G i k (u ∘ v) := by
  induction hu with
  | empty _ => exact hv
  | @cons i j l g r hg _ ih => exact Word.cons (g := g) (h := r ∘ v) hg (ih hv)

abbrev Gates (E : I → Type*) := ∀ i j k, (E j → E k → E i) → Prop

variable {F : Gates E}

/-- Test all the original two-slot sections. -/
def localTest (F : Gates E) (o : ∀ i, E i) (K : Type*) [Field K] :
    Family K (fun i => E i → K) := fun i =>
  { carrier := {f | f (o i) = 0 ∧
      ∀ j k T, F i j k T → ∀ x x' y y',
        f (T x y) - f (T x y') = f (T x' y) - f (T x' y')}
    zero_mem' := by
      refine ⟨rfl,?_⟩
      intros
      rfl
    add_mem' := by
      rintro f g ⟨fo,hf⟩ ⟨go,hg⟩
      constructor
      · simp only [Pi.add_apply,fo,go,add_zero]
      · intro j k T hT x x' y y'
        simp only [Pi.add_apply,add_sub_add_comm,hf j k T hT x x' y y',hg j k T hT x x' y y']
    smul_mem' := by
      rintro c f ⟨fo,hf⟩
      constructor
      · simp only [Pi.smul_apply,fo,smul_zero]
      · intro j k T hT x x' y y'
        simp only [Pi.smul_apply,← smul_sub,hf j k T hT x x' y y'] }

/-- Project the output through a word and a retraction. Vary both
inputs along arbitrary word images of the retract. -/
def projected (G : ∀ i j, (E j → E i) → Prop) (F : Gates E) (e : A → E b) (h : E b → A) :
    Tables A := fun L => ∃ i j k T, F i j k T ∧
      ∃ w u v, Word G b i w ∧ Word G j b u ∧ Word G k b v ∧
        L = fun x y => h (w (T (u (e x)) (v (e y))))

variable {W : Family K (fun i => E i → K)}

theorem restrict_law (hw : Word G b b (e ∘ h))
    (hle : W ≤ localTest F o K) (hs : Stable (sections G o K) W)
    {f : E b → K} (hf : f ∈ W b) : Law (projected G F e h) (f ∘ e) := by
  rintro _ ⟨i,j,k,T,hT,w,u,v,wg,_,_,rfl⟩ x x' y y'
  have hg := Stable.word G o hs (fun a g hg => (hle a hg).1) (hw.join wg) _ hf
  have ht := (hle i hg).2 j k T hT (u (e x)) (u (e x')) (v (e y)) (v (e y'))
  simpa only [pull, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply,
    sub_sub_sub_cancel_right] using ht

theorem Word.cover [Nontrivial A] (he : Function.LeftInverse h e) (ht : PairTransport G)
    (i : I) (x x' : E i) (hne : x ≠ x') :
    ∃ u, Word G i b u ∧ ∃ a a', u (e a) = x ∧ u (e a') = x' := by
  obtain ⟨a,a',ha⟩ := exists_pair_ne A
  obtain ⟨u,hu,hor⟩ := ht b i (e a) (e a') (he.injective.ne ha) x x' hne
  rcases hor with h1 | ⟨h1,h2⟩
  · exact ⟨u,hu,a,a',h1⟩
  · exact ⟨u,hu,a',a,h2,h1⟩

theorem pull_local [Nontrivial A] (he : Function.LeftInverse h e) (ht : PairTransport G)
    {f : A → K} (hf : Law (projected G F e h) f) (o : ∀ i, E i)
    {i : I} {w : E i → E b} (hw : Word G b i w) :
    pull K (o i) (h ∘ w) f ∈ localTest F o K i := by
  refine ⟨sub_self _,?_⟩
  intro j k T hT x x' y y'
  by_cases hx : x = x'
  · rw [hx]
  by_cases hy : y = y'
  · rw [hy,sub_self,sub_self]
  obtain ⟨u,hu,a,a',ha,ha'⟩ := Word.cover he ht j x x' hx
  obtain ⟨v,hv,c,c',hc,hc'⟩ := Word.cover he ht k y y' hy
  have hh := hf _ ⟨i,j,k,T,hT,w,u,v,hw,hu,hv,rfl⟩ a a' c c'
  simpa only [pull, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply,
    sub_sub_sub_cancel_right,ha,ha',hc,hc'] using hh

theorem pull_forever [Nontrivial A] (he : Function.LeftInverse h e) (ht : PairTransport G)
    {f : A → K} (hf : Law (projected G F e h) f) (o : ∀ i, E i)
    (n : ℕ) :
    pull K (o b) h f ∈ (prune (sections G o K))^[n] (localTest F o K) b := by
  apply all_words_mem G o _ (pull_local he ht hf o (Word.empty b))
  intro j g hg
  rw [pull_comp]
  exact pull_local he ht hf o hg

/-- The local test reaches the exact projected criterion in bounded
depth. The retract need not be a type, nor a minimum image. -/
theorem projected_test [Fintype I] [∀ i, Fintype (E i)] [Nontrivial A]
    (he : Function.LeftInverse h e) (hw : Word G b b (e ∘ h))
    (ht : PairTransport G) (F : Gates E) (o : ∀ i, E i) (K : Type*) [Field K]
    {n : ℕ} (hn : ∑ i, (Fintype.card (E i) - 1) ≤ n) :
    (prune (sections G o K))^[n] (localTest F o K) ≠ ⊥ ↔
    ∃ f : A → K, Law (projected G F e h) f ∧ ∃ a a', f a ≠ f a' := by
  constructor
  · intro hne
    have le := iter_le (sections G o K) (localTest F o K) n
    have hn' : budget (localTest F o K) ≤ n :=
      le_trans (Finset.sum_le_sum (fun j _ =>
        normalized_bound (o j) (localTest F o K j) (fun _ hf => hf.1))) hn
    have hs := iter_stable (sections G o K) (localTest F o K) hn'
    obtain ⟨a,a',ha⟩ := exists_pair_ne A
    obtain ⟨f,hf,hff⟩ := stable_separates G o ht hs (fun j _ hj => (le j hj).1)
      hne b (e a) (e a') (he.injective.ne ha)
    exact ⟨_,restrict_law hw le hs hf,a,a',hff⟩
  · rintro ⟨f,hf,a,a',ha⟩ hz
    have hmem := pull_forever he ht hf o n
    rw [hz] at hmem
    have eq := (Submodule.mem_bot K).mp hmem
    have z := (congrFun eq (e a)).trans (congrFun eq (e a')).symm
    have q : f (h (e a)) = f (h (e a')) := sub_left_inj.mp z
    exact ha (by rwa [he a,he a'] at q)

/-- Pair movement on actual types descends to the retract and its
projected tables. No transitivity assumption on a return group is needed. -/
theorem projected_moves (he : Function.LeftInverse h e) (hw : Word G b b (e ∘ h))
    (ht : PairTransport G) (F : Gates E) : MovesPairs (projected G F e h) := by
  intro x y hxy a a' haa
  obtain ⟨w,hw',hor⟩ := ht b b (e x) (e y) (he.injective.ne hxy) (e a) (e a')
    (he.injective.ne haa)
  refine ⟨h ∘ w ∘ e,?_,?_⟩
  · rintro _ ⟨i,j,k,T,hT,s,u,v,hs,hu,hv,rfl⟩
    exact ⟨i,j,k,T,hT,_,u,v,hw'.join (hw.join hs),hu,hv,rfl⟩
  · rcases hor with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · exact Or.inl ⟨(congrArg h h1).trans (he _),(congrArg h h2).trans (he _)⟩
    · exact Or.inr ⟨(congrArg h h1).trans (he _),(congrArg h h2).trans (he _)⟩

/-- A bounded linear test on the original alphabets, over a specified
prime field, detects the universal group of the retract. -/
theorem prime_projected_test [Fintype I] [∀ i, Fintype (E i)] [Finite A] [Nontrivial A]
    (he : Function.LeftInverse h e) (hw : Word G b b (e ∘ h))
    (ht : PairTransport G) {T : A → A → A} (hT : projected G F e h T)
    (hl : Latin T) (o : ∀ i, E i) (a : A) {p : ℕ} [Fact p.Prime] (hp : p ∣ Nat.card A)
    {n : ℕ} (hn : ∑ i, (Fintype.card (E i) - 1) ≤ n) :
    (prune (sections G o (ZMod p)))^[n] (localTest F o (ZMod p)) ≠ ⊥ ↔
      Nontrivial (Space (projected G F e h) a) := by
  have hm := projected_moves he hw ht F
  rw [projected_test he hw ht F o (ZMod p) hn]
  constructor
  · rintro ⟨f,hf,hne⟩
    exact (bijective_of_witness a hm hT hl hf hne).1.nontrivial
  · intro hs
    have hne := (readings_test a hm hT hl hp).2 hs
    obtain ⟨f,hf⟩ := exists_ne (0 : readings (projected G F e h) a p)
    refine ⟨f.val,f.property.1,?_⟩
    by_contra! hz
    exact hf (Subtype.ext (funext fun x => (hz x a).trans f.property.2))

end Response.QRS.Corner
