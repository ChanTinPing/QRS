module

public import Response.SATModel.Risk
@[expose] public section

/-!
A partial assignment records a deletion by `none`. A clause survives if a
literal is true or if it meets a deleted variable. The two extension tests
below do not ignore repeated names. Even repeated occurrences with opposite
signs are accounted for by their original literal semantics.
-/
noncomputable section
namespace Response.SATModel
open Finset Walk
open scoped BigOperators Classical

abbrev Partial (n : ℕ) := Fin n → Option Bool
variable {n : ℕ}

def passes (σ : Partial n) (l : Lit n) : Prop := σ l.1 ≠ some (!l.2)

def original (c : Clause n) : Set (Partial n) := {σ | ∃ j, passes σ (c j)}

def touched (x : Fin n) (c : Clause n) : Prop := ∃ j, (c j).1 = x

def base (x : Fin n) (c : Clause n) : Set (Partial n) :=
  {σ | touched x c ∨ σ ∈ original c}

def assign (x : Fin n) (b : Bool) (σ : Partial n) : Partial n :=
  Function.update σ x (some b)

def side (x : Fin n) (b : Bool) (c : Clause n) : Set (Partial n) :=
  {σ | touched x c → assign x b σ ∈ original c}

theorem side_univ {x : Fin n} {c : Clause n} (i : Fin 3) (hi : (c i).1 = x) :
    side x (c i).2 c = Set.univ := by
  apply Set.eq_univ_of_forall
  intro σ _
  exact ⟨i, by cases he : (c i).2 <;> simp [passes,assign,hi,he]⟩

theorem disjoint_tests (x : Fin n) :
    Separated (base x) (side x false) (side x true) := by
  intro c
  by_cases h : touched x c
  · have h0 : base x c = Set.univ := Set.eq_univ_of_forall fun _ => Or.inl h
    obtain ⟨i,hi⟩ := h
    have hh := side_univ i hi
    cases hb : (c i).2 <;> rw [hb] at hh
    · exact Or.inr (Or.inr ⟨h0,hh⟩)
    · exact Or.inr (Or.inl ⟨h0,hh⟩)
  · exact Or.inl ⟨Set.eq_univ_of_forall fun _ hx => (h hx).elim,
      Set.eq_univ_of_forall fun _ hx => (h hx).elim⟩

/-- The forced-false literals away from the distinguished name. -/
def forced (x : Fin n) (U : Set (Partial n)) (l : Lit n) :=
  l.1 ≠ x ∧ ∀ σ ∈ U, ¬ passes σ l

def enlarged (x : Fin n) (U : Set (Partial n)) (l : Lit n) :=
  forced x U l ∨ l.1 = x

def test (P : Prop) : ℝ := if P then 1 else 0

theorem test_mem (P : Prop) : test P ∈ Set.Icc (0:ℝ) 1 := by
  unfold test; split <;> simp

theorem test_all {A : Type} [Fintype A] (p : A → Prop) (m : ℕ) :
    (𝔼 c : Fin m → A, test (∀ i, p (c i))) = (𝔼 l : A, test (p l))^m := by
  induction m with
  | zero =>
    simp [test]
  | succ m ih =>
    have h (l : A) (c : Fin m → A) :
        test (∀ i, p (Fin.cons (α := fun _ => A) l c i)) =
          test (p l) * test (∀ i, p (c i)) := by
      by_cases hp : p l <;> simp [test,Fin.forall_fin_succ,hp]
    rw [expect_cons]
    simp only [h, ← mul_expect, ih, ← expect_mul, pow_succ']

theorem test_name (x : Fin n) : (𝔼 l : Lit n, test (l.1 = x)) = 1/n := by
  rw [← univ_product_univ, expect_product]
  simp only [Fintype.expect_const]
  rw [expect_eq_sum_div_card]
  rw [sum_eq_single x]
  · simp [test]
  · intro y _ hy; simp [test,hy]
  · simp

theorem enlarged_mean (x : Fin n) (U : Set (Partial n)) :
    (𝔼 l, test (enlarged x U l)) = (𝔼 l, test (forced x U l)) + 1/n := by
  have h (l : Lit n) :
      test (enlarged x U l) = test (forced x U l) + test (l.1 = x) := by
    by_cases he : l.1 = x <;> simp [enlarged,forced,test,he]
  simp only [h, expect_add_distrib, test_name]

theorem base_dead (x : Fin n) {U : Set (Partial n)} (hu : U.Nonempty) (c : Clause n) :
    dead (U ∩ base x c) = test (∀ i, forced x U (c i)) := by
  have h : U ∩ base x c = ∅ ↔ ∀ i, forced x U (c i) := by
    rw [Set.eq_empty_iff_forall_notMem]
    constructor
    · intro h i
      obtain ⟨σ,hs⟩ := hu
      exact ⟨fun hi => h σ ⟨hs,Or.inl ⟨i,hi⟩⟩,
        fun τ ht hi => h τ ⟨ht,Or.inr ⟨i,hi⟩⟩⟩
    · rintro h σ ⟨hs,⟨i,hi⟩|⟨i,hi⟩⟩
      · exact (h i).1 hi
      · exact (h i).2 σ hs hi
  simp [test,dead,h]

theorem side_dead (x : Fin n) (b : Bool) {U : Set (Partial n)} (hu : U.Nonempty)
    (c : Clause n) :
    dead (U ∩ side x b c) + dead (U ∩ base x c) ≤ test (∀ i, enlarged x U (c i)) := by
  rw [base_dead _ hu]
  by_cases h : touched x c
  · have h0 : ¬∀ i, forced x U (c i) := fun hall =>
      h.elim fun i hi => (hall i).1 hi
    rw [show test (∀ i, forced x U (c i)) = 0 by simp [test,h0],add_zero]
    rcases Set.eq_empty_or_nonempty (U ∩ side x b c) with h1|h1
    · have h2 : ∀ i, enlarged x U (c i) := by
        intro i
        by_cases hi : (c i).1 = x
        · exact Or.inr hi
        refine Or.inl ⟨hi,fun σ hs hp => ?_⟩
        have hc : assign x b σ ∈ original c := ⟨i,by simpa [passes,assign,hi] using hp⟩
        have hh : σ ∈ U ∩ side x b c := ⟨hs,fun _ => hc⟩
        rw [h1] at hh
        exact hh
      rw [h1,dead_empty]
      simp [test,h2]
    · rw [dead_eq h1]
      exact (test_mem _).1
  · have he : side x b c = Set.univ := Set.eq_univ_of_forall fun _ ht => (h ht).elim
    rw [he,Set.inter_univ,dead_eq hu,zero_add]
    by_cases h1 : ∀ i, forced x U (c i)
    · have h2 : ∀ i, enlarged x U (c i) := fun i => Or.inl (h1 i)
      simp [test,h1,h2]
    · rw [show test (∀ i, forced x U (c i)) = 0 by simp [test,h1]]
      exact (test_mem _).1

theorem base_cubic (x : Fin n) {U : Set (Partial n)} (hu : U.Nonempty) :
    hazard (base x) U = (𝔼 l, test (forced x U l))^3 := by
  rw [hazard,dead_eq hu,sub_zero,← test_all]
  exact expect_congr rfl fun c _ => base_dead x hu c

theorem side_cubic (x : Fin n) (b : Bool) {U : Set (Partial n)} (hu : U.Nonempty) :
    hazard (side x b) U + hazard (base x) U ≤ ((𝔼 l, test (forced x U l)) + 1/n)^3 := by
  rw [← enlarged_mean, ← test_all,hazard,hazard,dead_eq hu,sub_zero,sub_zero]
  change (𝔼 c, dead (U ∩ side x b c)) + (𝔼 c, dead (U ∩ base x c)) ≤ _
  rw [← expect_add_distrib]
  exact expect_le_expect fun c _ => side_dead x b hu c

private theorem cubic_compare {d a z p : ℝ} (hd : 1 ≤ d)
    (ha : a ∈ Set.Icc (0:ℝ) 1) (hz : 0 ≤ z) (hu : z ≤ 1)
    (hp : p + a^3 ≤ (a + 1/d)^3) :
    d * z * p ≤ 9 * (a^3 + z^3 + 1/d) := by
  have hd0 : 0 < d := by linarith
  have hz' : z*a^2 ≤ a^3 + z^3 := by
    rcases le_total z a with h|h
    · exact (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans
        (by rw [← pow_succ']; exact le_add_of_nonneg_right (by positivity))
    · exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.1 h 2) hz).trans
        (by rw [← pow_succ']; exact le_add_of_nonneg_left (pow_nonneg ha.1 _))
  have hza : z * a ≤ 1 := (mul_le_of_le_one_left ha.1 hu).trans ha.2
  have hzd : z ≤ d := hu.trans hd
  calc
    _ ≤ d * z * ((a + 1/d)^3 - a^3) :=
      mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mpr hp) (by positivity)
    _ = 3*(z*a^2) + 3*(z*a)/d + z/d^2 := by field_simp; ring
    _ ≤ 3*(a^3 + z^3) + 3*1/d + d/d^2 := by gcongr
    _ ≤ _ := by
      rw [show d/d^2 = 1/d by field_simp,mul_div_assoc]
      linarith [pow_nonneg ha.1 3,pow_nonneg hz 3,one_div_pos.mpr hd0]

theorem short_side [NeZero n] (x : Fin n) (b : Bool) : Short n (base x) (side x b) := by
  intro U z hz hu
  rcases Set.eq_empty_or_nonempty U with h|h
  · rw [h,hazard,hazard,run_empty,run_empty,sub_self,mul_zero]
    positivity
  have hs := side_cubic x b h
  rw [base_cubic x h] at hs ⊢
  have hn : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  exact cubic_compare hn ⟨expect_nonneg fun _ _ => (test_mem _).1,
    expect_le univ_nonempty fun _ _ => (test_mem _).2⟩ hz hu hs

def erased (σ : Partial n) := univ.filter fun i => σ i = none
def feasible (n j : ℕ) : Set (Partial n) := {σ | (erased σ).card ≤ j}

theorem mem_erased (σ : Partial n) (x : Fin n) : x ∈ erased σ ↔ σ x = none := by
  simp [erased]

theorem erase_assign (x : Fin n) (b : Bool) (σ : Partial n) :
    erased (assign x b σ) = (erased σ).erase x := by
  ext i
  by_cases h : i = x <;> simp [mem_erased,mem_erase,assign,h]

theorem assign_feasible (x : Fin n) (b : Bool) {j : ℕ} {σ : Partial n}
    (h : σ ∈ feasible n j) : assign x b σ ∈ feasible n j := by
  change (erased (assign x b σ)).card ≤ _
  rw [erase_assign]
  exact (card_le_card (erase_subset _ _)).trans h

theorem restore (x : Fin n) (b : Bool) {c : Clause n} {σ : Partial n}
    (h : σ ∈ base x c) (hs : σ ∈ side x b c) : assign x b σ ∈ original c := by
  by_cases hu : touched x c
  · exact hs hu
  obtain ⟨i,hi⟩ := h.resolve_left hu
  have he : (c i).1 ≠ x := fun eq => hu ⟨i,eq⟩
  exact ⟨i, by simpa [assign,passes,he] using hi⟩

theorem omit_name (x : Fin n) (b : Bool) {c : Clause n} {σ : Partial n}
    (h : σ ∈ original c) : assign x b σ ∈ base x c := by
  by_cases hu : touched x c
  · exact Or.inl hu
  obtain ⟨i,hi⟩ := h
  have he : (c i).1 ≠ x := fun eq => hu ⟨i,eq⟩
  exact Or.inr ⟨i, by simpa [assign,passes,he] using hi⟩

def survivors {k : ℕ} (j : ℕ) (F : Formula n k) :=
  surviving (feasible n j) original F

def omitted {k : ℕ} (x : Fin n) (j : ℕ) (F : Formula n k) :=
  surviving (feasible n j) (base x) F

theorem extension_dead {k j : ℕ} {F : Formula n k} (h : survivors j F = ∅)
    (x : Fin n) (b : Bool) :
    omitted x j F ∩ surviving Set.univ (side x b) F = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro σ ⟨⟨hs,hb⟩,_,hc⟩
  have ht : assign x b σ ∈ survivors j F :=
    ⟨assign_feasible x b hs,fun i => restore x b (hb i) (hc i)⟩
  rw [h] at ht
  exact ht

/-- Joint indicator with an arbitrary suffix of real tests. -/
def gain {k u : ℕ} (x : Fin n) (j : ℕ) (F : Formula n k) (G : Formula n u) :=
  live (surviving (omitted x j F) (base x) G) *
  dead (omitted x j F ∩ surviving Set.univ (side x false) F) *
  dead (omitted x j F ∩ surviving Set.univ (side x true) F)

theorem gain_nonneg {k u : ℕ} (x : Fin n) (j : ℕ) (F : Formula n k) (G : Formula n u) :
    0 ≤ gain x j F G :=
  mul_nonneg (mul_nonneg (live_mem _).1 (dead_mem _).1) (dead_mem _).1

theorem charge_names {k u : ℕ} (j : ℕ) (F : Formula n k) (G : Formula n u) :
    ((j:ℝ)+1) * (live (surviving (survivors (j+1) F) original G) - live (survivors j F)) ≤
      ∑ x, gain x j F G := by
  have hn := sum_nonneg (s := univ) (fun x _ => gain_nonneg x j F G)
  rcases Set.eq_empty_or_nonempty (survivors j F) with he|he
  · rw [he,live_empty,sub_zero]
    rcases Set.eq_empty_or_nonempty (surviving (survivors (j+1) F) original G) with hu|hu
    · rw [hu,live_empty,mul_zero]; exact hn
    rw [live_eq hu,mul_one]
    obtain ⟨σ,⟨hs,hf⟩,hg⟩ := hu
    have hcard : (erased σ).card = j+1 := by
      refine le_antisymm hs (Nat.succ_le_of_lt (not_le.mp ?_))
      intro h
      have hw : σ ∈ survivors j F := ⟨h,hf⟩
      rw [he] at hw
      exact hw
    have cost (x : Fin n) (hx : x ∈ erased σ) : gain x j F G = 1 := by
      have hb : assign x false σ ∈ feasible n j := by
        change (erased (assign x false σ)).card ≤ j
        rw [erase_assign,card_erase_of_mem hx,hcard]
        exact le_rfl
      have hw : (surviving (omitted x j F) (base x) G).Nonempty :=
        ⟨assign x false σ, ⟨hb,fun i => omit_name x false (hf i)⟩,
          fun i => omit_name x false (hg i)⟩
      rw [gain,live_eq hw,extension_dead he x false,extension_dead he x true,dead_empty]
      norm_num
    calc
      _ = ∑ _x ∈ erased σ, (1:ℝ) := by simp [hcard]
      _ = ∑ x ∈ erased σ, gain x j F G := sum_congr rfl fun x hx => (cost x hx).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => gain_nonneg x j F G
  · rw [live_eq he]
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (sub_nonpos.mpr (live_mem _).2)).trans hn

def aliveProb (n j k : ℕ) := run (@original n) k live (feasible n j)

theorem expected_gain [NeZero n] (x : Fin n) (j k u : ℕ) :
    (𝔼 F : Formula n k, 𝔼 G : Formula n u, gain x j F G) =
      joint (base x) (side x false) (side x true) (run (base x) u live) k
        (feasible n j) Set.univ Set.univ := by
  rw [joint_formula]
  simp only [gain,omitted,← expect_mul,run_formula]

theorem charge_mean [NeZero n] (j k u : ℕ) :
    ((j:ℝ)+1) * (aliveProb n (j+1) (k+u) - aliveProb n j k) ≤
      ∑ x : Fin n, joint (base x) (side x false) (side x true) (run (base x) u live) k
        (feasible n j) Set.univ Set.univ := by
  have h : (𝔼 F : Formula n k, 𝔼 G : Formula n u,
      ((j:ℝ)+1) * (live (surviving (survivors (j+1) F) original G) - live (survivors j F))) ≤
      (𝔼 F : Formula n k, 𝔼 G : Formula n u, ∑ x, gain x j F G) :=
    expect_le_expect fun F _ => expect_le_expect fun G _ => charge_names j F G
  simp only [← mul_expect,expect_sub_distrib,Fintype.expect_const,expect_sum_comm,
    expected_gain] at h
  unfold aliveProb
  rw [← run_append,run_formula,run_formula]
  simpa only [survivors,run_formula] using h

/-- At any integer deletion budget j, a cubic delay leaves a tail of size
O(n/((j+1)t)). No assumption on the law of minimizers enters the bound. -/
theorem delayed_increment (hn : 0 < n) (j : ℕ) {M t : ℕ} (hM : M ≤ 8*n) (ht : t^3 ≤ 8*n) :
    t * ((j:ℝ)+1) * ∑ k ∈ range (M+1),
      (aliveProb n (j+1) (k+t^3) - aliveProb n j k) ≤ 10000000000*n := by
  let : NeZero n := ⟨hn.ne'⟩
  have h := sum_le_sum (s := range (M+1)) fun k _ => charge_mean (n := n) j k (t^3)
  rw [← mul_sum,sum_comm] at h
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans ?_
  rw [mul_sum]
  have hh := sum_le_sum (s := (univ : Finset (Fin n))) fun x _ =>
    two_extensions (disjoint_tests x) (short_side x false) (short_side x true) hn hM ht
      (feasible n j)
  simpa [mul_comm] using hh

end Response.SATModel

#print axioms Response.SATModel.delayed_increment
