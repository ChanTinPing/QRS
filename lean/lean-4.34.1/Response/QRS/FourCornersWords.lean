module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
@[expose] public section

/-!
# Testing additive readings by finitely many simultaneous pullbacks

For a typed system of linear reading spaces, each round keeps precisely those
readings that pass now and whose one-step pullbacks also pass. In the
specialization to normalized scalar readings on finite alphabets, the result
after a linear number of rounds is exact for *all* finite words. No
enumeration of the semigroup is needed. This is the descending test in
FOUR-CORNERS §5; the local equations are deliberately parameters.
-/

namespace Response.QRS.Corner

variable {K I : Type*} [Field K] {V : I → Type*} [∀ i, AddCommGroup (V i)]
  [∀ i, Module K (V i)]

abbrev Family (K : Type*) [Field K] (V : I → Type*) [∀ i, AddCommGroup (V i)]
    [∀ i, Module K (V i)] := ∀ i, Submodule K (V i)

variable (S : ∀ i j, (V i →ₗ[K] V j) → Prop)

/-- One simultaneous pullback test. A section from alphabet j to alphabet i
acts in the other direction on readings. -/
def prune (W : Family K V) : Family K V :=
  fun i => W i ⊓ ⨅ j, ⨅ g, ⨅ (_ : S i j g), (W j).comap g

theorem mem_prune {W : Family K V} {i : I} {x : V i} :
    x ∈ prune S W i ↔ x ∈ W i ∧ ∀ j g, S i j g → g x ∈ W j := by
  simp only [prune, Submodule.mem_inf, Submodule.mem_iInf, Submodule.mem_comap]

theorem prune_le (W : Family K V) : prune S W ≤ W :=
  fun _ _ h => ((mem_prune S).mp h).1

theorem prune_mono : Monotone (prune S) := by
  intro W U le i x hx
  obtain ⟨h,k⟩ := (mem_prune S).mp hx
  exact (mem_prune S).mpr ⟨le i h, fun j g hg => le j (k j g hg)⟩

def Stable (W : Family K V) : Prop :=
  ∀ i j g, S i j g → ∀ x ∈ W i, g x ∈ W j

theorem stable_iff_fixed {W : Family K V} : Stable S W ↔ prune S W = W := by
  constructor
  · intro h
    exact le_antisymm (prune_le S W)
      (fun i x hx => (mem_prune S).mpr ⟨hx, fun j g hg => h i j g hg x hx⟩)
  · intro h i j g hg x hx
    have hh : x ∈ prune S W i := h.symm ▸ hx
    exact ((mem_prune S).mp hh).2 j g hg

theorem iter_le (W : Family K V) (n : ℕ) : (prune S)^[n] W ≤ W := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (prune_le S _).trans ih

theorem le_iter {U W : Family K V} (hs : Stable S U) (h : U ≤ W) (n : ℕ) :
    U ≤ (prune S)^[n] W := by
  have k := (prune_mono S).iterate n h
  rwa [Function.iterate_fixed ((stable_iff_fixed S).mp hs)] at k

section Finite
variable [Fintype I] [∀ i, FiniteDimensional K (V i)]

noncomputable def budget (W : Family K V) : ℕ := ∑ i, Module.finrank K (W i)

theorem budget_drop {W : Family K V} (h : prune S W ≠ W) :
    budget (prune S W) < budget W := by
  obtain ⟨le,i,hi⟩ := Pi.lt_def.mp (lt_of_le_of_ne (prune_le S W) h)
  refine Finset.sum_lt_sum (fun j _ => Submodule.finrank_mono (le j))
    ⟨i,Finset.mem_univ i,lt_of_not_ge ?_⟩
  exact fun e => hi.ne (Submodule.eq_of_le_of_finrank_le hi.le e)

theorem iter_stable (W : Family K V) {n : ℕ} (h : budget W ≤ n) :
    Stable S ((prune S)^[n] W) := by
  induction n generalizing W with
  | zero =>
    apply (stable_iff_fixed S).mpr
    by_contra hn
    have k := budget_drop S (W := W) hn
    omega
  | succ n ih =>
    by_cases he : prune S W = W
    · rw [Function.iterate_fixed he]
      exact (stable_iff_fixed S).mpr he
    rw [Function.iterate_succ_apply]
    exact ih _ (Nat.le_of_lt_succ ((budget_drop S he).trans_le h))

theorem iter_greatest (W : Family K V) {n : ℕ} (h : budget W ≤ n) :
    IsGreatest {U | U ≤ W ∧ Stable S U} ((prune S)^[n] W) :=
  ⟨⟨iter_le S W n, iter_stable S W h⟩,fun _ k => le_iter S k.2 k.1 n⟩

end Finite

section Letters
variable {A B C : Type*}

/-- Pullback with constants removed at the input origin. -/
def pull (K : Type*) [Field K] (b : B) (g : B → A) : (A → K) →ₗ[K] (B → K) where
  toFun f y := f (g y) - f (g b)
  map_add' _ _ := funext fun _ => add_sub_add_comm _ _ _ _
  map_smul' c _ := funext fun _ => (smul_sub c _ _).symm

theorem pull_comp (K : Type*) [Field K] (b : B) (c : C) (g : B → A) (h : C → B) (f : A → K) :
    pull K c h (pull K b g f) = pull K c (g ∘ h) f := by
  funext x
  exact sub_sub_sub_cancel_right _ _ _

theorem normalized_bound [Fintype A] (o : A) (W : Submodule K (A → K))
    (h : ∀ f ∈ W, f o = 0) : Module.finrank K W ≤ Fintype.card A - 1 := by
  let e : (A → K) →ₗ[K] K := LinearMap.proj o
  have he : LinearMap.range e = ⊤ := LinearMap.range_eq_top.mpr (fun k => ⟨fun _ => k, rfl⟩)
  have hdim := LinearMap.finrank_range_add_finrank_ker e
  rw [he, finrank_top, Module.finrank_self, Module.finrank_pi] at hdim
  have k := Submodule.finrank_mono (show W ≤ LinearMap.ker e from fun f hf => h f hf)
  omega

end Letters

section Words
variable {E : I → Type*} (G : ∀ i j, (E j → E i) → Prop)
  (o : ∀ i, E i)

inductive Word : ∀ i j, (E j → E i) → Prop
  | empty (i : I) : Word i i id
  | cons {i j k : I} {g : E j → E i} {h : E k → E j} :
      G i j g → Word j k h → Word i k (g ∘ h)

/-- The induced linear maps on normalized scalar readings. -/
def sections (K : Type*) [Field K] (i j : I)
    (L : (E i → K) →ₗ[K] (E j → K)) : Prop :=
  ∃ g, G i j g ∧ L = pull K (o j) g

variable {W : Family K (fun i => E i → K)}

theorem Stable.word (hs : Stable (sections G o K) W)
    (hn : ∀ i f, f ∈ W i → f (o i) = 0)
    {i j : I} {g : E j → E i} (hg : Word G i j g)
    (f : E i → K) (hf : f ∈ W i) : pull K (o j) g f ∈ W j := by
  induction hg with
  | empty i =>
    have h : pull K (o i) id f = f := by
      funext x
      exact (congrArg (f x - ·) (hn i f hf)).trans (sub_zero _)
    rwa [h]
  | @cons i j k g h h1 _ ih =>
    rw [← pull_comp K (o j)]
    exact ih _ (hs i j _ ⟨g,h1,rfl⟩ f hf)

theorem all_words_mem {i : I} (f : E i → K) (hf : f ∈ W i)
    (h : ∀ j g, Word G i j g → pull K (o j) g f ∈ W j) (n : ℕ) :
    f ∈ (prune (sections G o K))^[n] W i := by
  induction n generalizing i with
  | zero => exact hf
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    refine (mem_prune _).mpr ⟨ih _ hf h,?_⟩
    rintro j _ ⟨g,hg,rfl⟩
    apply ih _ (h j g (Word.cons hg (Word.empty j)))
    intro k r hr
    rw [pull_comp]
    exact h k _ (Word.cons hg hr)

/-- Pair transport only in the unordered sense, between the actual types. -/
def PairTransport : Prop :=
  ∀ i j (x y : E i), x ≠ y → ∀ a b : E j, a ≠ b →
    ∃ g, Word G j i g ∧ ((g x = a ∧ g y = b) ∨ (g x = b ∧ g y = a))

/-- Any nonzero stable family of normalized readings separates every
letter pair in every type. No choice of a minimum image is needed. -/
theorem stable_separates (ht : PairTransport G) (hs : Stable (sections G o K) W)
    (hn : ∀ i f, f ∈ W i → f (o i) = 0) (hne : W ≠ ⊥)
    (i : I) (x y : E i) (h : x ≠ y) : ∃ f ∈ W i, f x ≠ f y := by
  have ex : ∃ j, ∃ f ∈ W j, ∃ a, f a ≠ 0 := by
    by_contra! hz
    exact hne (bot_unique fun j f hf => (Submodule.mem_bot K).mpr (funext (hz j f hf)))
  obtain ⟨j,f,hf,a,ha⟩ := ex
  have hh := hn j f hf
  obtain ⟨g,hg,hor⟩ := ht i j x y h a (o j) (fun he => ha (he ▸ hh))
  refine ⟨_,Stable.word G o hs hn hg f hf,?_⟩
  intro he
  have e : f (g x) = f (g y) := sub_left_inj.mp he
  rcases hor with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · exact ha ((h1 ▸ h2 ▸ e : f a = f (o j)).trans hh)
  · exact ha ((h1 ▸ h2 ▸ e.symm : f a = f (o j)).trans hh)


variable [Fintype I] [∀ i, Fintype (E i)]

/-- Exact all-word criterion, with a bound independent of the number of
sections or their semigroup. The local space W may impose arbitrary
homogeneous tests, subject to fixing the additive constant. -/
theorem finite_word_test (hn : ∀ i f, f ∈ W i → f (o i) = 0)
    {i : I} (f : E i → K) {n : ℕ} (h : ∑ j, (Fintype.card (E j) - 1) ≤ n) :
    f ∈ (prune (sections G o K))^[n] W i ↔
      f ∈ W i ∧ ∀ j g, Word G i j g → pull K (o j) g f ∈ W j := by
  constructor
  · intro hf
    have hn' : budget W ≤ n :=
      le_trans (Finset.sum_le_sum (fun j _ => normalized_bound (o j) _ (hn j))) h
    have le := iter_le (sections G o K) W n
    have hs := iter_stable (sections G o K) W hn'
    exact ⟨le i hf, fun j g hg => le j (Stable.word G o hs
      (fun a x hx => hn a x (le a hx)) hg f hf)⟩
  · exact fun x => all_words_mem G o f x.1 x.2 n

end Words

end Response.QRS.Corner
