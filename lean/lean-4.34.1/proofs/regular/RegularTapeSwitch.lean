module

public import RegularPortSwitch
public import RegularEmbeddingCount
@[expose] public section

/-! Exact sampling without replacement from the star histogram. The
density need only be invariant under vertex permutations. -/
open Finset Equiv
open scoped Classical
noncomputable section
namespace Response.Regular.PairingLimit.Planted

variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

def exchangeable (F : (V → W) → ℝ) : Prop :=
  ∀ y (σ : Perm V), F (y ∘ σ) = F y

def specified (x y : V → W) (s : Finset V) := ∀ v ∈ s, y v = x v

def uses (x : V → W) (s : Finset V) (w : W) := (s.filter fun v => x v = w).card

def placements (x : V → W) (s : Finset V) (hist : W → ℕ) : ℝ :=
  ∏ w, ((hist w).descFactorial (uses x s w) : ℝ)

omit [Fintype V] in
theorem placements_step (x : V → W) (s : Finset V) (hist : W → ℕ)
    {i : V} (hi : i ∉ s) :
    placements x (insert i s) hist =
      ((hist (x i) - uses x s (x i) : ℕ) : ℝ) * placements x s hist := by
  let f (w) := ((hist w).descFactorial (uses x s w) : ℝ)
  let a := ((hist (x i) - uses x s (x i) : ℕ) : ℝ)
  have e : (∏ w, (if x i = w then a else 1) * f w) = a * placements x s hist := by
    rw [prod_mul_distrib,prod_ite_eq,ite_eq_left (mem_univ _)]
    rfl
  rw [← e]
  refine prod_congr rfl fun w _ => ?_
  unfold uses
  rw [filter_insert]
  by_cases h : x i = w
  · subst w
    rw [ite_eq_left rfl,card_insert_of_notMem (by simp [hi]),Nat.descFactorial_succ,
      Nat.cast_mul,ite_eq_left rfl]
    rfl
  · rw [ite_eq_right h,ite_eq_right h,one_mul]
    rfl

omit [Fintype W] in
private theorem remaining_count (x y : V → W) (s : Finset V)
    (h : specified x y s) (w : W) :
    ((univ \ s).filter fun j => y j = w).card = histogram y w - uses x s w := by
  have eq : (univ \ s).filter (fun j => y j = w) =
      (univ.filter fun j => y j = w) \ (s.filter fun j => x j = w) := by
    ext j
    by_cases hj : j ∈ s <;> simp [hj,show j ∈ s → y j = x j from h j]
  have sub : (s.filter fun j => x j = w) ⊆ (univ.filter fun j => y j = w) := by
    intro j hj
    obtain ⟨m,e⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨mem_univ _,(h _ m).trans e⟩
  rw [eq,card_sdiff_of_subset sub,histogram,Fintype.card_subtype]
  rfl

private theorem tape_step (x : V → W) (s : Finset V) {i : V} (hi : i ∉ s)
    (F : (V → W) → ℝ) (hF : exchangeable F) :
    ((Fintype.card V - s.card : ℕ) : ℝ) *
      (∑ y, if specified x y (insert i s) then F y else 0) =
    ∑ y, if specified x y s then F y * ((histogram y (x i) - uses x s (x i) : ℕ) : ℝ)
      else 0 := by
  have swap_one (j : V) (hj : j ∈ univ \ s) :
      (∑ y, if specified x y (insert i s) then F y else 0) =
      ∑ y, if specified x y s ∧ y j = x i then F y else 0 := by
    let π : Perm (V → W) := Equiv.arrowCongr (swap i j) (Equiv.refl W)
    have e (y : V → W) : π y = y ∘ swap i j := by ext; simp [π]
    rw [← Equiv.sum_comp π (fun y => if specified x y (insert i s) then F y else 0)]
    refine sum_congr rfl fun y _ => ?_
    have a (v) (hv : v ∈ s) : swap i j v = v :=
      swap_apply_of_ne_of_ne (by rintro rfl; contradiction)
        (by rintro rfl; exact (mem_sdiff.mp hj).2 hv)
    have eq : specified x (π y) (insert i s) ↔ specified x y s ∧ y j = x i := by
      rw [e]
      constructor
      · intro t
        exact ⟨fun v hv => by simpa [a v hv] using t v (mem_insert_of_mem hv),
          by simpa using t i (mem_insert_self _ _)⟩
      · rintro ⟨t,b⟩ v hv
        rcases mem_insert.mp hv with rfl|hs
        · simpa using b
        · simpa [a v hs] using t v hs
    simp only [eq,show F (π y) = F y by rw [e,hF]]
  have num : (univ \ s).card = Fintype.card V - s.card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ]
  rw [← num,← nsmul_eq_mul,← sum_const,sum_congr rfl swap_one,sum_comm]
  refine sum_congr rfl fun y _ => ?_
  by_cases h : specified x y s
  · simp only [h,true_and,ite_true,← sum_filter,sum_const,nsmul_eq_mul,
      remaining_count x y s h,mul_comm]
  · simp [h]

theorem tape_exact (x : V → W) (s : Finset V)
    (F : (V → W) → ℝ) (hF : exchangeable F) :
    ((Fintype.card V).descFactorial s.card : ℝ) *
      (∑ y, if specified x y s then F y else 0) =
      ∑ y, F y * placements x s (histogram y) := by
  induction s using Finset.induction_on generalizing F with
  | empty => simp [specified,placements,uses]
  | @insert i s hi ih =>
    let G (y : V → W) := F y * ((histogram y (x i) - uses x s (x i) : ℕ) : ℝ)
    have hg : exchangeable G := by
      intro y σ
      unfold G
      rw [histogram_comp,hF]
    rw [card_insert_of_notMem hi,Nat.descFactorial_succ,Nat.cast_mul,mul_comm _ (((Fintype.card V).descFactorial s.card) : ℝ),
      mul_assoc,tape_step x s hi F hF]
    refine (ih G hg).trans ?_
    exact sum_congr rfl fun y _ => by rw [placements_step _ _ _ hi,← mul_assoc]

#print axioms tape_exact
#print axioms matches_exact
end Response.Regular.PairingLimit.Planted
