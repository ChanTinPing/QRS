module

public import ZigzagFibreRepair
public import Mathlib.Data.Fin.Tuple.Basic
@[expose] public section

/-!
# Exact reconstruction from the observed labels

The shared fair bits and the actual completion are coupled along a list
of free edges. On unrevealed edges the terminal law is uniform on the
remaining completions. A complete list therefore gives the conditional
graph exactly and preserves present fresh edges outside the holes.
-/
open Finset
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue (fibre)

variable {n b : ℕ}

abbrev Edge (n : ℕ) := Fin n × Fin n

def threshold (Y : Finset (Label n b)) (P A : ER.Edges n) (e : Edge n) : ℝ :=
  (hit Y P A e).card / ((completions Y P A).card : ℝ)

theorem hit_eq (Y : Finset (Label n b)) (P A : ER.Edges n) (e : Edge n) :
    hit Y P A e = completions Y (insert e P) A := by
  ext G
  simp only [hit, mem_filter, mem_completions, insert_subset_iff]
  tauto

theorem miss_eq (Y : Finset (Label n b)) (P A : ER.Edges n) (e : Edge n) :
    miss Y P A e = completions Y P (insert e A) := by
  ext G
  simp only [miss, mem_filter, mem_completions, disjoint_insert_right]
  tauto

private theorem threshold_not (Y : Finset (Label n b)) (P A : ER.Edges n) (e : Edge n)
    (h : (completions Y P A).Nonempty) :
    1 - threshold Y P A e =
      (completions Y P (insert e A)).card / ((completions Y P A).card : ℝ) := by
  have pos : (0:ℝ) < (completions Y P A).card := by exact_mod_cast card_pos.mpr h
  have eq := card_filter_add_card_filter_not (s:=completions Y P A) (fun G => e ∈ G.val)
  have sum : ((hit Y P A e).card : ℝ) + (miss Y P A e).card = (completions Y P A).card := by
    exact_mod_cast eq
  rw [← miss_eq, threshold]
  field_simp [pos.ne']
  linarith

def stepMass (q : ℝ) (fresh actual : Bool) : ℝ :=
  if actual then (if fresh then 1/2 else q-1/2) else (if fresh then 0 else 1-q)

def jointMass (Y : Finset (Label n b)) :
    (todo : List (Edge n)) → ER.Edges n → ER.Edges n →
      (Fin todo.length → Bool) → Graph n → ℝ
  | [], P, A, _, G =>
    if G ∈ completions Y P A then 1 / ((completions Y P A).card : ℝ) else 0
  | e :: todo, P, A, bits, G =>
    if e ∈ G.val then
      stepMass (threshold Y P A e) (bits 0) true * jointMass Y todo (insert e P) A (Fin.tail bits) G
    else
      stepMass (threshold Y P A e) (bits 0) false * jointMass Y todo P (insert e A) (Fin.tail bits) G

theorem jointMass_zero (Y : Finset (Label n b)) (todo : List (Edge n)) (P A : ER.Edges n)
    (bits : Fin todo.length → Bool) (G : Graph n) (hG : G ∉ completions Y P A) :
    jointMass Y todo P A bits G = 0 := by
  induction todo generalizing P A with
  | nil => simp only [jointMass, ite_eq_right hG]
  | cons e todo ih =>
    by_cases h : e ∈ G.val
    · have h' : G ∉ completions Y (insert e P) A := by
        rw [← hit_eq]
        exact fun g => hG (mem_filter.mp g).1
      rw [jointMass, ite_eq_left h, ih _ _ _ h', mul_zero]
    · have h' : G ∉ completions Y P (insert e A) := by
        rw [← miss_eq]
        exact fun g => hG (mem_filter.mp g).1
      rw [jointMass, ite_eq_right h, ih _ _ _ h', mul_zero]

/-- Averaging over the shared bits gives precisely the uniform conditional
law at the start of the reveal, even if the list stops early. -/
theorem jointMass_actual (Y : Finset (Label n b)) (todo : List (Edge n)) (P A : ER.Edges n)
    (G : Graph n) :
    (∑ bits : Fin todo.length → Bool, jointMass Y todo P A bits G) =
      if G ∈ completions Y P A then 1 / ((completions Y P A).card : ℝ) else 0 := by
  induction todo generalizing P A with
  | nil => simp [jointMass]
  | cons e todo ih =>
    by_cases hG : G ∈ completions Y P A
    · have hc : (completions Y P A).Nonempty := ⟨G, hG⟩
      have hcp : (0:ℝ) < (completions Y P A).card := by exact_mod_cast card_pos.mpr hc
      let coords : Bool × (Fin todo.length → Bool) ≃ (Fin (e::todo).length → Bool) :=
        Fin.consEquiv (fun _ : Fin (todo.length+1) => Bool)
      have head (b : Bool) (x : Fin todo.length → Bool) : coords (b,x) 0 = b :=
        Fin.cons_zero (α:=fun _ : Fin (todo.length+1) => Bool) b x
      have tail (b : Bool) (x : Fin todo.length → Bool) : Fin.tail (coords (b,x)) = x :=
        Fin.tail_cons (α:=fun _ : Fin (todo.length+1) => Bool) b x
      rw [← coords.sum_comp (fun bits => jointMass Y (e::todo) P A bits G),
        Fintype.sum_prod_type, Fintype.sum_bool]
      by_cases he : e ∈ G.val
      · have child : G ∈ completions Y (insert e P) A := by
          rw [← hit_eq]
          exact mem_filter.mpr ⟨hG, he⟩
        have hchild : (0:ℝ) < (completions Y (insert e P) A).card := by
          exact_mod_cast card_pos.mpr ⟨G,child⟩
        simp only [head, tail, jointMass, ite_eq_left he, stepMass, Bool.false_eq_true, ite_false,
          ite_true, ← mul_sum, ih, ite_eq_left child, ite_eq_left hG]
        have eq : threshold Y P A e =
            (completions Y (insert e P) A).card / ((completions Y P A).card:ℝ) := by
          unfold threshold
          rw [hit_eq]
        rw [eq]
        field_simp [hchild.ne', hcp.ne']
        ring
      · have child : G ∈ completions Y P (insert e A) := by
          rw [← miss_eq]
          exact mem_filter.mpr ⟨hG, he⟩
        have hchild : (0:ℝ) < (completions Y P (insert e A)).card := by
          exact_mod_cast card_pos.mpr ⟨G,child⟩
        simp only [head, tail, jointMass, ite_eq_right he, stepMass, Bool.false_eq_true, ite_false,
          ite_true, ← mul_sum, ih, ite_eq_left child, ite_eq_left hG]
        rw [threshold_not Y P A e hc, zero_mul, zero_add]
        field_simp [hchild.ne', hcp.ne']
    · simp [jointMass_zero Y _ _ _ _ G hG, hG]

theorem initial_completions (Y : Finset (Label n b)) :
    completions Y ∅ (Zigzag.holes Y) = fibre Y := by
  ext G
  simp only [mem_completions, fibre, mem_filter, mem_univ, true_and, empty_subset]
  exact ⟨And.left, fun h => ⟨h, (alive _ _).mp h.ge⟩⟩

/-- Each bit equal to true is preserved by the output graph. The claim
applies only to the listed edges, which may omit the forced holes. -/
theorem jointMass_preserves (Y : Finset (Label n b)) (todo : List (Edge n)) (P A : ER.Edges n)
    (bits : Fin todo.length → Bool) (G : Graph n) (h : jointMass Y todo P A bits G ≠ 0) :
    ∀ i : Fin todo.length, bits i = true → todo[i] ∈ G.val := by
  induction todo generalizing P A with
  | nil => exact fun i => Fin.elim0 i
  | cons e todo ih =>
    intro i hi
    rw [jointMass] at h
    by_cases he : e ∈ G.val
    · rw [ite_eq_left he] at h
      refine Fin.cases ?_ (fun j => ?_) i hi
      · intro _
        exact he
      · intro hb
        exact ih _ _ _ (right_ne_zero_of_mul h) j hb
    · rw [ite_eq_right he] at h
      refine Fin.cases ?_ (fun j => ?_) i hi
      · intro hb
        simp [stepMass, hb] at h
      · intro hb
        exact ih _ _ _ (right_ne_zero_of_mul h) j hb

def FreeEdges (Y : Finset (Label n b)) (todo : List (Edge n)) (P A : ER.Edges n) : Prop :=
  todo.Nodup ∧ ∀ e ∈ todo, e ∈ ER.pairs n ∧ e ∉ P ∧ e ∉ A ∧ e ∉ Zigzag.holes Y

theorem free_tail {Y : Finset (Label n b)} {todo : List (Edge n)} {P A : ER.Edges n}
    {e : Edge n} (h : FreeEdges Y (e::todo) P A) :
    FreeEdges Y todo (insert e P) A ∧ FreeEdges Y todo P (insert e A) := by
  obtain ⟨ne, nodup⟩ := List.nodup_cons.mp h.1
  have tail (f : Edge n) (hf : f ∈ todo) : f ∈ ER.pairs n ∧ f ∉ P ∧ f ∉ A ∧
      f ∉ Zigzag.holes Y ∧ f ≠ e :=
    let ⟨p,hp,ha,hy⟩ := h.2 f (List.mem_cons_of_mem _ hf)
    ⟨p,hp,ha,hy,fun eq => ne (eq ▸ hf)⟩
  constructor
  · refine ⟨nodup, fun f hf => ?_⟩
    obtain ⟨p,hp,ha,hy,hne⟩ := tail f hf
    exact ⟨p, by simp only [mem_insert, not_or, hne, hp, not_false_eq_true, and_self], ha,hy⟩
  · refine ⟨nodup, fun f hf => ?_⟩
    obtain ⟨p,hp,ha,hy,hne⟩ := tail f hf
    exact ⟨p, hp, by simp only [mem_insert, not_or, hne, ha, not_false_eq_true, and_self], hy⟩

theorem threshold_bounds (Y : Finset (Label n b)) (P A : ER.Edges n) (e : Edge n)
    (he : e ∈ ER.pairs n) (hp : e ∉ P) (ha : e ∉ A) (hy : e ∉ Zigzag.holes Y)
    (h : (completions Y P A).Nonempty) : 1/2 ≤ threshold Y P A e ∧ threshold Y P A e ≤ 1 := by
  have lower := (repair_extra_probability_le Y P A he hp ha hy h).1
  have pos : (0:ℝ) < (completions Y P A).card := by exact_mod_cast card_pos.mpr h
  constructor
  · unfold threshold
    linarith
  · apply (div_le_one pos).mpr
    exact_mod_cast card_filter_le _ _

theorem jointMass_nonneg (Y : Finset (Label n b)) (todo : List (Edge n)) (P A : ER.Edges n)
    (free : FreeEdges Y todo P A) (bits : Fin todo.length → Bool) (G : Graph n) :
    0 ≤ jointMass Y todo P A bits G := by
  induction todo generalizing P A with
  | nil => unfold jointMass; split <;> positivity
  | cons e todo ih =>
    by_cases h : G ∈ completions Y P A
    · obtain ⟨he,hp,ha,hy⟩ := free.2 e List.mem_cons_self
      obtain ⟨lo,hi⟩ := threshold_bounds Y P A e he hp ha hy ⟨G,h⟩
      obtain ⟨L,R⟩ := free_tail free
      have step (b : Bool) : 0 ≤ stepMass (threshold Y P A e) (bits 0) b := by
        cases b <;> cases bits 0 <;> simp [stepMass] <;> linarith only [lo,hi]
      rw [jointMass]
      split
      · exact mul_nonneg (step true) (ih _ _ L _)
      · exact mul_nonneg (step false) (ih _ _ R _)
    · rw [jointMass_zero Y _ _ _ _ G h]

/-- Every specified fair bit string retains its product probability
after summing out the actual completion. -/
theorem jointMass_fresh (Y : Finset (Label n b)) (todo : List (Edge n)) (P A : ER.Edges n)
    (free : FreeEdges Y todo P A) (bits : Fin todo.length → Bool)
    (h : (completions Y P A).Nonempty) :
    (∑ G, jointMass Y todo P A bits G) = (1/2:ℝ)^todo.length := by
  induction todo generalizing P A with
  | nil =>
    have pos : (0:ℝ) < (completions Y P A).card := by exact_mod_cast card_pos.mpr h
    rw [List.length_nil, pow_zero]
    simp only [jointMass, ← sum_filter, sum_const, nsmul_eq_mul, filter_mem_eq_inter, univ_inter]
    rw [one_div, mul_inv_cancel₀ pos.ne']
  | cons e todo ih =>
    let q := threshold Y P A e
    let l (G : Graph n) := jointMass Y todo (insert e P) A (Fin.tail bits) G
    let r (G : Graph n) := jointMass Y todo P (insert e A) (Fin.tail bits) G
    have row (G : Graph n) :
        jointMass Y (e::todo) P A bits G =
          stepMass q (bits 0) true * l G + stepMass q (bits 0) false * r G := by
      by_cases hg : e ∈ G.val
      · have out : G ∉ completions Y P (insert e A) := by
          rw [← miss_eq]
          exact fun x => (mem_filter.mp x).2 hg
        simp only [jointMass, ite_eq_left hg, r, jointMass_zero _ _ _ _ _ _ out, mul_zero, add_zero, l, q]
      · have out : G ∉ completions Y (insert e P) A := by
          rw [← hit_eq]
          exact fun x => hg (mem_filter.mp x).2
        simp only [jointMass, ite_eq_right hg, l, jointMass_zero _ _ _ _ _ _ out, mul_zero, zero_add, r, q]
    obtain ⟨he,hp,ha,hy⟩ := free.2 e List.mem_cons_self
    have lo := (threshold_bounds Y P A e he hp ha hy h).1
    obtain ⟨L,R⟩ := free_tail free
    have hL : (completions Y (insert e P) A).Nonempty := by
      by_contra absent
      have zero : (hit Y P A e).card = 0 := by
        rw [hit_eq]
        exact Nat.eq_zero_of_not_pos fun h => absent (card_pos.mp h)
      unfold threshold at lo
      rw [zero, Nat.cast_zero, zero_div] at lo
      norm_num at lo
    rw [sum_congr rfl (fun G _ => row G), sum_add_distrib, ← mul_sum, ← mul_sum, show
      (∑ G, l G) = (1/2:ℝ)^todo.length from ih _ _ L _ hL]
    conv_rhs => rw [List.length_cons, pow_succ]
    by_cases hR : (completions Y P (insert e A)).Nonempty
    · rw [show (∑ G, r G) = (1/2:ℝ)^todo.length from ih _ _ R _ hR]
      cases bits 0 <;> simp [stepMass] <;> ring
    · have hq : q = 1 := by
        have zero := threshold_not Y P A e h
        have empty : (completions Y P (insert e A)).card = 0 :=
          Nat.eq_zero_of_not_pos fun h => hR (card_pos.mp h)
        rw [empty, Nat.cast_zero, zero_div] at zero
        change 1 - q = 0 at zero
        linarith
      rw [hq]
      cases bits 0 <;> simp [stepMass] <;> ring

theorem initial_free (Y : Finset (Label n b)) :
    FreeEdges Y (ER.pairs n \ Zigzag.holes Y).toList ∅ (Zigzag.holes Y) := by
  refine ⟨nodup_toList _, fun e he => ?_⟩
  obtain ⟨hp,ha⟩ := mem_sdiff.mp (mem_toList.mp he)
  exact ⟨hp,notMem_empty e,ha,ha⟩

/-- On the full list of free edges the joint weights are a finite coupling
of independent fair bits and the actual uniform observation fibre. -/
theorem reconstruct (Y : Finset (Label n b)) (h : (fibre Y).Nonempty) :
    let todo := (ER.pairs n \ Zigzag.holes Y).toList
    let μ := jointMass Y todo ∅ (Zigzag.holes Y)
    (∀ bits G, 0 ≤ μ bits G) ∧
      (∀ bits, (∑ G, μ bits G) = (1/2:ℝ)^todo.length) ∧
      (∀ G, (∑ bits, μ bits G) = if G ∈ fibre Y then 1 / ((fibre Y).card:ℝ) else 0) ∧
      (∀ bits G, μ bits G ≠ 0 → ∀ i : Fin todo.length, bits i = true → todo[i] ∈ G.val) := by
  intro todo μ
  have ready : FreeEdges Y todo ∅ (Zigzag.holes Y) := initial_free Y
  have h' : (completions Y ∅ (Zigzag.holes Y)).Nonempty := by rwa [initial_completions]
  refine ⟨jointMass_nonneg Y _ _ _ ready, fun _ => jointMass_fresh Y _ _ _ ready _ h', ?_, ?_⟩
  · intro G
    simpa only [initial_completions] using jointMass_actual Y todo ∅ (Zigzag.holes Y) G
  · exact jointMass_preserves Y _ _ _

/-- Condition on the entire fresh string and its first bit being absent.
The next-edge addition probability is the hazard for the current actual
prefix, independently of the remaining fresh bits. -/
theorem next_add_probability (Y : Finset (Label n b)) (todo : List (Edge n)) (P A : ER.Edges n)
    (e : Edge n) (free : FreeEdges Y (e::todo) P A)
    (bits : Fin (e::todo).length → Bool) (fresh : bits 0 = false)
    (h : (completions Y P A).Nonempty) :
    (∑ G, if e ∈ G.val then jointMass Y (e::todo) P A bits G else 0) /
      (1/2:ℝ)^(e::todo).length = 2 * (threshold Y P A e - 1/2) := by
  obtain ⟨he,hp,ha,hy⟩ := free.2 e List.mem_cons_self
  have lo := (threshold_bounds Y P A e he hp ha hy h).1
  have child : (completions Y (insert e P) A).Nonempty := by
    by_contra absent
    have zero : (hit Y P A e).card = 0 := by
      rw [hit_eq]
      exact Nat.eq_zero_of_not_pos fun h => absent (card_pos.mp h)
    unfold threshold at lo
    rw [zero, Nat.cast_zero, zero_div] at lo
    norm_num at lo
  have row (G : Graph n) : (if e ∈ G.val then jointMass Y (e::todo) P A bits G else 0) =
      (threshold Y P A e - 1/2) * jointMass Y todo (insert e P) A (Fin.tail bits) G := by
    by_cases hz : e ∈ G.val
    · simp [hz, jointMass, fresh, stepMass]
    · have off : G ∉ completions Y (insert e P) A := by
        rw [← hit_eq]
        exact fun a => hz (mem_filter.mp a).2
      rw [ite_eq_right hz, jointMass_zero _ _ _ _ _ _ off, mul_zero]
  rw [sum_congr rfl (fun G _ => row G), ← mul_sum,
    jointMass_fresh Y _ _ _ (free_tail free).1 _ child]
  change (threshold Y P A e - 1/2) * (1/2:ℝ)^todo.length /
    (1/2:ℝ)^(todo.length+1) = _
  rw [pow_succ]
  have pos : (0:ℝ) < (1/2:ℝ)^todo.length := by positivity
  field_simp [pos.ne']

theorem next_add_probability_le (Y : Finset (Label n b)) (todo : List (Edge n)) (P A : ER.Edges n)
    (e : Edge n) (free : FreeEdges Y (e::todo) P A)
    (bits : Fin (e::todo).length → Bool) (fresh : bits 0 = false)
    (h : (completions Y P A).Nonempty) :
    (∑ G, if e ∈ G.val then jointMass Y (e::todo) P A bits G else 0) /
      (1/2:ℝ)^(e::todo).length ≤
      ∑ B ∈ candidates Y P e, 1 / (2:ℝ)^(required Y A e B).card := by
  obtain ⟨he,hp,ha,hy⟩ := free.2 e List.mem_cons_self
  rw [next_add_probability Y todo P A e free bits fresh h]
  exact (repair_extra_probability_le Y P A he hp ha hy h).2

end Response.Zigzag.Replica.FibreRepair
