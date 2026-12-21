module

public import Response.SumFree.Final.Arcs
@[expose] public section

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Walk
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

open Transport
variable {P Q F : Finset (ZMod N)} {e : Event (ZMod N)}


namespace Arc
variable {A : ℝ}
variable {a b c : Dart N} {u v l : List (Dart N)}


omit [NeZero m] in
theorem closed_bound (hd : 0 < d) :
    ∑ x, kernel s d C m (n+1) x ∅ x ∅ ≤ cost s (n+1) d C m := by
  simp only [kernel_eq,cost,failures,paths,sum_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro u hu
  have hn : u ≠ [] := by intro he;simpa [he] using mem_words.mp hu
  obtain ⟨a,u,rfl⟩ := List.exists_cons_of_ne_nil hn
  rw [sum_eq_single_of_mem a.src (mem_univ _)]
  · split
    next h =>
      simp [h.legal_path,h.closed hn]
    split_ifs <;> first | exact le_rfl | exact weight_nonneg hd _
  intro x _ hx
  simp [occurs,hx]

omit [NeZero m] in
theorem returns_bound (hd : 0 < d) :
    returns s d C m k ≤ ∑ n ∈ range k, cost s (n+1) d C m := by
  unfold returns bundle
  rw [sum_comm]
  exact sum_le_sum fun _ _ => closed_bound hd

def critical (s : Finset (ZMod N)) (u : List (Dart N)) :=
  badPath s u ∧ ¬badPath s u.tail ∧ ¬badPath s u.dropLast

def seeds (s : Finset (ZMod N)) (n : ℕ) := (paths s n).filter (critical s)

def seedCost (s : Finset (ZMod N)) (n : ℕ) (d C : ℝ) (m : ℕ) :=
  ∑ u ∈ seeds s n, weight d C m u

theorem legal.tail (h : legal s u) : legal s u.tail := by
  cases u
  · exact h
  rw [legal] at h
  exact h.2.2

theorem legal.dropLast (h : legal s u) : legal s u.dropLast := by
  by_cases hn : u = []
  · subst u; exact h
  apply legal.prefix (v := [u.getLast hn])
  rwa [List.dropLast_append_getLast]

end Arc

end Walk
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Walk
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

open Transport
variable {P Q F : Finset (ZMod N)} {e : Event (ZMod N)}

namespace Arc
variable {A : ℝ}

variable {a b c : Dart N} {u v l : List (Dart N)}


omit [NeZero m] [NeZero N] in
theorem extensions (hd : 0 < d) (L : Finset (List (Dart N))) (T : List (Dart N) → Finset (Dart N))
    (f : List (Dart N) → Dart N → List (Dart N))
    (hf : ∀ u a, weight d C m (f u a) = Walk.mass d C m a.bag * weight d C m u)
    (ht : ∀ u ∈ L, ∑ a ∈ T u, Walk.mass d C m a.bag ≤ A) :
    ∑ u ∈ (L.sigma T).image (fun p => f p.1 p.2), weight d C m u ≤
      A * ∑ u ∈ L, weight d C m u := by
  have h : ∀ I : Finset (Σ _ : List (Dart N), Dart N),
      ∑ u ∈ I.image (fun p => f p.1 p.2), weight d C m u ≤
        ∑ p ∈ I, weight d C m (f p.1 p.2) := by
    intro I
    induction I using Finset.induction_on with
    | empty => simp
    | @insert p I hp ih =>
      rw [image_insert,sum_insert hp]
      by_cases hh : f p.1 p.2 ∈ I.image (fun p => f p.1 p.2)
      · rw [insert_eq_of_mem hh]
        exact ih.trans (le_add_of_nonneg_left (weight_nonneg hd _))
      rw [sum_insert hh]
      exact add_le_add le_rfl ih
  apply (h _).trans
  rw [sum_sigma,mul_sum]
  apply sum_le_sum
  intro u hu
  simp only [hf,← sum_mul]
  exact mul_le_mul_of_nonneg_right (ht u hu) (weight_nonneg hd _)

def left (s : Finset (ZMod N)) (u : List (Dart N)) :=
  (darts s).filter fun a => ∀ b ∈ u.head?, a.dst = b.src
def right (s : Finset (ZMod N)) (u : List (Dart N)) :=
  (darts s).filter fun a => ∀ b ∈ u.getLast?, a.src = b.dst

def prepends (s : Finset (ZMod N)) (n : ℕ) :=
  ((failures s n).sigma (left s)).image (fun p => p.2 :: p.1)
def appends (s : Finset (ZMod N)) (n : ℕ) :=
  ((failures s n).sigma (right s)).image (fun p => p.1 ++ [p.2])

omit [NeZero m] in
theorem Bound.prepend (H : Bound s d C A m) :
    ∑ u ∈ prepends s (n+1), weight d C m u ≤ A * cost s (n+1) d C m := by
  apply extensions H.pos _ (left s) (fun u a => a::u) (fun _ _ => weight_cons)
  intro u hu
  obtain ⟨hl,hh,_⟩ := mem_failures.mp hu
  cases u with
  | nil => simp at hl
  | cons a u =>
    rw [legal] at hh
    simpa [left] using H.dst hh.1.1

omit [NeZero m] in
theorem Bound.append (H : Bound s d C A m) :
    ∑ u ∈ appends s (n+1), weight d C m u ≤ A * cost s (n+1) d C m := by
  apply extensions H.pos _ (right s) (fun u a => u ++ [a]) (fun _ _ => weight_snoc)
  intro u hu
  obtain ⟨hl,hh,_⟩ := mem_failures.mp hu
  have hn : u ≠ [] := by rintro rfl;simp at hl
  have hv := hh.member (List.getLast_mem hn)
  simpa [right,List.getLast?_eq_some_getLast hn] using H.src hv.2.1

end Arc

end Walk
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Walk
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

open Transport
variable {P Q F : Finset (ZMod N)} {e : Event (ZMod N)}


namespace Arc
variable {A : ℝ}
variable {a b c : Dart N} {u v l : List (Dart N)}


theorem cover (h : u ∈ failures s (n+2)) :
    u ∈ seeds s (n+2) ∪ prepends s (n+1) ∪ appends s (n+1) := by
  obtain ⟨hl,hh,hb⟩ := mem_failures.mp h
  by_cases ht : badPath s u.tail
  · cases u with
    | nil => simp at hl
    | cons a u =>
      rw [legal] at hh
      have hu : u ∈ failures s (n+1) :=
        mem_failures.mpr ⟨by simpa using hl,hh.2.2,ht⟩
      have ha : a ∈ left s u := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hh.1⟩,
        fun b hb => (hh.2.1 b hb).1⟩
      exact mem_union_left _ (mem_union_right _ (mem_image.mpr
        ⟨⟨u,a⟩,mem_sigma.mpr ⟨hu,ha⟩,rfl⟩))
  by_cases hp : badPath s u.dropLast
  · have hn : u ≠ [] := by rintro rfl;simp at hl
    have hl' : u.dropLast.length = n+1 := by simp [hl]
    have hv := mem_failures.mpr ⟨hl',hh.dropLast,hp⟩
    have ha : u.getLast hn ∈ right s u.dropLast := by
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hh.member (List.getLast_mem hn)⟩,?_⟩
      intro a ha
      have hd : u.dropLast ≠ [] := by intro he;rw [he] at hl';simp at hl'
      rw [List.getLast?_eq_some_getLast hd] at ha
      obtain rfl : u.dropLast.getLast hd = a := by simpa using ha
      have hh' : legal s (u.dropLast.dropLast ++
          [u.dropLast.getLast hd,u.getLast hn]) := by
        rw [show [u.dropLast.getLast hd,u.getLast hn] =
          [u.dropLast.getLast hd] ++ [u.getLast hn] by rfl,← List.append_assoc,
          List.dropLast_append_getLast,List.dropLast_append_getLast]
        exact hh
      exact hh'.middle.1.symm
    exact mem_union_right _ (mem_image.mpr
      ⟨⟨_,_⟩,mem_sigma.mpr ⟨hv,ha⟩,List.dropLast_append_getLast hn⟩)
  exact mem_union_left _ (mem_union_left _ (mem_filter.mpr
    ⟨mem_paths.mpr ⟨hl,hh⟩,hb,ht,hp⟩))

end Arc

end Walk
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Walk
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

open Transport
variable {P Q F : Finset (ZMod N)} {e : Event (ZMod N)}

namespace Arc
variable {A : ℝ}

variable {a b c : Dart N} {u v l : List (Dart N)}


omit [NeZero N] [NeZero m] in
theorem union_cost (hd : 0 < d) (L T : Finset (List (Dart N))) :
    ∑ u ∈ L ∪ T, weight d C m u ≤
      ∑ u ∈ L, weight d C m u + ∑ u ∈ T, weight d C m u := by
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => weight_nonneg hd _)

omit [NeZero m] in
theorem Bound.recurrence (H : Bound s d C A m) (n : ℕ) :
    cost s (n+2) d C m ≤ seedCost s (n+2) d C m + 2*A*cost s (n+1) d C m := by
  have h : failures s (n+2) ⊆ seeds s (n+2) ∪ prepends s (n+1) ∪ appends s (n+1) :=
    fun _ h => cover h
  apply (sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => weight_nonneg H.pos _)).trans
  apply (union_cost H.pos _ _).trans
  apply (add_le_add ((union_cost H.pos _ _).trans (add_le_add le_rfl H.prepend)) H.append).trans
  unfold seedCost
  exact le_of_eq (by ring)

theorem singleton_bad (h : [a] ∈ failures s 1) : ¬SafeRows s {a.src} ∨ ¬SafeRows s {a.dst} := by
  obtain ⟨_,hh,hb⟩ := mem_failures.mp h
  rw [legal] at hh
  have hp := hh.1.size
  rcases hb with hb|hb
  · simp [safe] at hb;tauto
  simp [labels,size] at hb
  omega

end Arc

end Walk
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Walk
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

open Transport
variable {P Q F : Finset (ZMod N)} {e : Event (ZMod N)}


namespace Arc
variable {A : ℝ}
variable {a b c : Dart N} {u v l : List (Dart N)}


omit [NeZero m] in
theorem endpointCharge (hA : 0 ≤ A) (f : Dart N → ZMod N)
    (hf : ∀ a, valid s a → f a ∈ ordinarySet s)
    (hb : ∀ x ∈ ordinarySet s,
      ∑ a ∈ (darts s).filter (fun a => f a = x), Walk.mass d C m a.bag ≤ A) :
    ∑ a ∈ darts s, bad s (f a) * Walk.mass d C m a.bag ≤ A * badRows s := by
  have he : ∀ a ∈ darts s, bad s (f a) * Walk.mass d C m a.bag =
      ∑ x ∈ ordinarySet s, bad s x * (if f a = x then Walk.mass d C m a.bag else 0) := by
    intro a ha
    simp [mul_ite,hf a (mem_filter.mp ha).2]
  rw [sum_congr rfl he,sum_comm,mul_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (sum_le_sum_of_subset_of_nonneg (show ordinarySet s ⊆ available s from filter_subset _ _)
      (f := bad s) (fun _ _ _ => bad_pos _ _)) hA)
  rw [sum_mul]
  apply sum_le_sum
  intro x hx
  rw [← mul_sum,← sum_filter]
  exact mul_le_mul_of_nonneg_left (hb x hx) (bad_pos _ _)

omit [NeZero m] in
theorem Bound.base (H : Bound s d C A m) (hA : 0 ≤ A) :
    cost s 1 d C m ≤ 2*A*badRows s := by
  have hu : failures s 1 ⊆ (darts s).image (fun a => [a]) := by
    intro u h
    obtain ⟨hl,hh,_⟩ := mem_failures.mp h
    obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp hl
    rw [legal] at hh
    exact mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,hh.1⟩,rfl⟩
  have he : failures s 1 = ((darts s).image (fun a => [a])).filter (fun u => u ∈ failures s 1) :=
    by ext u;exact ⟨fun h => mem_filter.mpr ⟨hu h,h⟩,fun h => (mem_filter.mp h).2⟩
  rw [cost,he,sum_filter,sum_image (by intro a _ b _ h;simpa using h)]
  rw [show 2*A*badRows s = A*badRows s + A*badRows s by ring]
  apply le_trans _ (add_le_add
    (endpointCharge hA Dart.src (fun _ h => h.1) (fun _ h => H.src h))
    (endpointCharge hA Dart.dst (fun _ h => h.2.1) (fun _ h => H.dst h)))
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro a _
  have hp := mass_pos (C := C) (m := m) H.pos a.bag
  have hs := mul_nonneg (bad_pos s a.src) hp
  have ht := mul_nonneg (bad_pos s a.dst) hp
  split
  next h =>
    rcases singleton_bad h with h|h
    · simpa [weight,bad,mark,h] using le_add_of_nonneg_right ht (a := Walk.mass d C m a.bag)
    simpa [weight,bad,mark,h] using le_add_of_nonneg_left hs (a := Walk.mass d C m a.bag)
  exact add_nonneg hs ht

end Arc

end Walk
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Walk
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

open Transport
variable {P Q F : Finset (ZMod N)} {e : Event (ZMod N)}


namespace Arc
variable {A : ℝ}
variable {a b c : Dart N} {u v l : List (Dart N)}


def source (s : Finset (ZMod N)) (k : ℕ) (d C A : ℝ) (m : ℕ) :=
  2*A*badRows s + ∑ n ∈ range k, seedCost s (n+2) d C m

omit [NeZero m] in
theorem Bound.source_base (H : Bound s d C A m) (k : ℕ) :
    2*A*badRows s ≤ source s k d C A m :=
  le_add_of_nonneg_right (sum_nonneg fun _ _ => sum_nonneg fun _ _ => weight_nonneg H.pos _)

omit [NeZero m] in
theorem Bound.iterate (H : Bound s d C A m) (hA : 0 ≤ A) (hn : n ≤ k) :
    cost s (n+1) d C m ≤ (1+2*A)^n * source s k d C A m := by
  have hp : 0 ≤ 2*A*badRows s := mul_nonneg (by positivity) (sum_nonneg fun _ _ => bad_pos _ _)
  have hs := hp.trans (H.source_base k)
  induction n with
  | zero => simpa using (H.base hA).trans (H.source_base k)
  | succ n ih =>
    have he : seedCost s (n+2) d C m ≤ source s k d C A m :=
      le_trans (single_le_sum (fun i _ => show 0 ≤ seedCost s (i+2) d C m from
        sum_nonneg fun _ _ => weight_nonneg H.pos _) (mem_range.mpr hn))
        (le_add_of_nonneg_left hp)
    have hf := he.trans (le_mul_of_one_le_left hs
      (one_le_pow₀ (show 1 ≤ 1+2*A by linarith) (n := n)))
    apply ((H.recurrence n).trans (add_le_add hf
      (mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity)))).trans
    rw [pow_succ]
    exact le_of_eq (by ring)

omit [NeZero m] in
theorem Bound.total (H : Bound s d C A m) (hA : 0 ≤ A) :
    returns s d C m k ≤ k*(1+2*A)^k * source s k d C A m := by
  apply (returns_bound H.pos).trans
  rw [mul_assoc,← nsmul_eq_mul,← card_range (n := k),← sum_const]
  simp only [card_range]
  apply sum_le_sum
  intro n hn
  have hn' := (mem_range.mp hn).le
  have hp : 0 ≤ 2*A*badRows s := mul_nonneg (by positivity) (sum_nonneg fun _ _ => bad_pos _ _)
  exact (H.iterate hA hn').trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by linarith) hn') (hp.trans (H.source_base k)))

end Arc

end Walk
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Walk
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

open Transport
variable {P Q F : Finset (ZMod N)} {e : Event (ZMod N)}

namespace Arc
variable {A : ℝ}

variable {a b c : Dart N} {u v l : List (Dart N)}


theorem legal.capacity (h : legal s u) : (labels u).card ≤ size u + 1 := by
  induction u with
  | nil => simp [labels,size]
  | cons a u ih =>
    rw [legal] at h
    rw [labels_cons,size_cons]
    have hh := ih h.2.2
    have hc := h.1.size
    have hu := card_union_add_card_inter a.bag (labels u)
    by_cases he : u = []
    · subst u;simp [labels,size];omega
    have hx : a.dst ∈ labels u := by
      obtain ⟨b,u,rfl⟩ := List.exists_cons_of_ne_nil he
      rw [labels_cons,(h.2.1 b rfl).1]
      exact mem_union_left _ ((h.2.2.member (List.mem_cons_self)).ends.1)
    have hp : 0 < (a.bag ∩ labels u).card := card_pos.mpr ⟨_,mem_inter.mpr ⟨h.1.ends.2.1,hx⟩⟩
    omega

def fresh (s : Finset (ZMod N)) (u : List (Dart N)) :=
  legal s u ∧ safe s u ∧ (labels u).card = size u + 1

theorem fresh_of (h : legal s u) (hg : ¬badPath s u) : fresh s u := by
  unfold badPath at hg
  push Not at hg
  exact ⟨h,hg.1,le_antisymm h.capacity hg.2⟩

theorem fresh.cut (h : fresh s (a::u)) (hn : u ≠ []) :
    fresh s u ∧ a.bag ∩ labels u = {a.dst} := by
  have hh := h.1
  rw [legal] at hh
  have hx : a.dst ∈ labels u := by
    obtain ⟨b,u,rfl⟩ := List.exists_cons_of_ne_nil hn
    rw [labels_cons,(hh.2.1 b rfl).1]
    exact mem_union_left _ ((hh.2.2.member (List.mem_cons_self)).ends.1)
  have hp := mem_inter.mpr ⟨hh.1.ends.2.1,hx⟩
  have ht := hh.2.2.capacity
  have hc := hh.1.size
  have hs := h.2.2
  rw [labels_cons,size_cons] at hs
  have hu := card_union_add_card_inter a.bag (labels u)
  have hi : 0 < (a.bag ∩ labels u).card := card_pos.mpr ⟨_,hp⟩
  refine ⟨⟨hh.2.2,fun b hb => h.2.1 b (List.mem_cons_of_mem _ hb),by omega⟩,?_⟩
  exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr hp)
    (by rw [card_singleton];omega)).symm

end Arc

end Walk
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Walk
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

open Transport
variable {P Q F : Finset (ZMod N)} {e : Event (ZMod N)}


namespace Arc
variable {A : ℝ}
variable {a b c : Dart N} {u v l : List (Dart N)}


theorem fresh.snoc (h : fresh s (u ++ [a])) (hn : u ≠ []) :
    fresh s u ∧ a.bag ∩ labels u = {a.src} := by
  have ha : valid s a := h.1.member (List.mem_append_right _ (by simp))
  have hh := h.1.prefix
  have hx : a.src ∈ labels u := by
    have hl : legal s (u.dropLast ++ [u.getLast hn,a]) := by
      rw [show [u.getLast hn,a] = [u.getLast hn] ++ [a] by rfl,← List.append_assoc,
        List.dropLast_append_getLast]
      exact h.1
    rw [← hl.middle.1]
    exact mem_biUnion.mpr ⟨_,List.mem_toFinset.mpr (List.getLast_mem hn),
      (hh.member (List.getLast_mem hn)).ends.2.1⟩
  have hp := mem_inter.mpr ⟨ha.ends.1,hx⟩
  have ht := hh.capacity
  have hc := ha.size
  have hs := h.2.2
  rw [labels_snoc,size_append,union_comm] at hs
  simp only [size,List.map_singleton,List.sum_singleton] at hs
  have hu := card_union_add_card_inter a.bag (labels u)
  have hi : 0 < (a.bag ∩ labels u).card := card_pos.mpr ⟨_,hp⟩
  unfold size at ht
  refine ⟨⟨hh,fun b hb => h.2.1 b (List.mem_append_left _ hb),by unfold size;omega⟩,?_⟩
  exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr hp)
    (by rw [card_singleton];omega)).symm

theorem critical.parts (h : critical s (a :: (u ++ [b]))) (hl : legal s (a :: (u ++ [b]))) :
    fresh s (a::u) ∧ fresh s (u ++ [b]) ∧ safe s (a :: (u ++ [b])) ∧
      (labels (a :: (u ++ [b]))).card ≤ size (a :: (u ++ [b])) := by
  have hp : fresh s (a::u) := by
    have hf := fresh_of hl.dropLast h.2.2
    rw [← List.cons_append,List.dropLast_append_cons] at hf
    simpa using hf
  have ht : fresh s (u ++ [b]) := fresh_of hl.tail h.2.1
  have hs : safe s (a :: (u ++ [b])) := by
    intro c hc
    rcases List.mem_cons.mp hc with rfl|hc
    · exact hp.2.1 _ (List.mem_cons_self)
    exact ht.2.1 _ hc
  exact ⟨hp,ht,hs,h.1.resolve_left (not_not.mpr hs)⟩

end Arc

end Walk
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Walk
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

open Transport
variable {P Q F : Finset (ZMod N)} {e : Event (ZMod N)}


namespace Arc
variable {A : ℝ}
variable {a b c : Dart N} {u v l : List (Dart N)}


theorem critical.share (h : critical s (a :: (u ++ [b]))) (hl : legal s (a :: (u ++ [b]))) :
    ∃ z ∈ a.bag, z ∈ b.bag ∧ z ∉ labels u ∧ z ≠ a.dst ∧ z ≠ b.src := by
  obtain ⟨hp,ht,_,hs⟩ := h.parts hl
  have ha := hl.member List.mem_cons_self
  have hc := ha.size
  rw [labels_cons,size_cons] at hs
  have he := ht.2.2
  have hu := card_union_add_card_inter a.bag (labels (u ++ [b]))
  have hi : 2 ≤ (a.bag ∩ labels (u ++ [b])).card := by omega
  obtain ⟨z,hz,hne⟩ : ∃ z ∈ a.bag ∩ labels (u ++ [b]), z ≠ a.dst := by
    by_contra! hn
    have hv := card_le_card (show a.bag ∩ labels (u ++ [b]) ⊆ {a.dst} from
      fun _ hx => mem_singleton.mpr (hn _ hx))
    rw [card_singleton] at hv
    omega
  rw [labels_snoc,mem_inter,mem_union] at hz
  by_cases hn : u = []
  · subst u
    rw [legal] at hl
    have hj := (hl.2.1 b rfl).1
    exact ⟨z,hz.1,by simpa [labels] using hz.2,by simp [labels],hne,by rwa [← hj]⟩
  have hn' : z ∉ labels u := by
    intro hz'
    have hh := mem_inter.mpr ⟨hz.1,hz'⟩
    rw [(hp.cut hn).2] at hh
    exact hne (mem_singleton.mp hh)
  have hb : b.src ∈ labels u := (mem_inter.mp
    (show b.src ∈ b.bag ∩ labels u by rw [(ht.snoc hn).2];simp)).2
  exact ⟨z,hz.1,hz.2.resolve_left hn',hn',hne,fun he => hn' (he.symm ▸ hb)⟩

theorem critical.card (h : critical s (a :: (u ++ [b]))) (hl : legal s (a :: (u ++ [b]))) :
    (labels (a :: (u ++ [b]))).card + 1 ≥ size (a :: (u ++ [b])) := by
  have he := (h.parts hl).2.1.2.2
  have ha := (hl.member List.mem_cons_self).size
  have hh := card_le_card (subset_union_right (s₁ := a.bag) (s₂ := labels (u ++ [b])))
  rw [labels_cons,size_cons]
  omega

end Arc

end Walk
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Walk
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

open Transport
variable {P Q F : Finset (ZMod N)} {e : Event (ZMod N)}

namespace Generate
variable {U V W T : Finset (ZMod N)} {z : ZMod N} {r h : ℕ}


def forced (U : Finset (ZMod N)) := U.biUnion fun x => U.biUnion (Local.options x)

inductive Recipe (N : ℕ) : ℕ → Finset (ZMod N) → Prop
  | nil : Recipe N 0 ∅
  | free {r : ℕ} {U : Finset (ZMod N)} (x : ZMod N) : Recipe N r U → x ∉ U → Recipe N (r+1) (insert x U)
  | fixed {r : ℕ} {U : Finset (ZMod N)} (x : ZMod N) : Recipe N r U → x ∉ U → x ∈ forced U → Recipe N r (insert x U)

def small (n : ℕ) (U : Finset (ZMod N)) := ∃ r, Recipe N r U ∧ 2*r ≤ U.card + n

def Schur (T : Finset (ZMod N)) :=
  T.card = 3 ∧ ∃ x y z, T = {x,y,z} ∧ Triple x y z

omit [NeZero N] in
theorem Schur.permute (ht : Schur T) (hx : x ∈ T) (hy : y ∈ T) (hz : z ∈ T)
    (h1 : x ≠ y) (h2 : x ≠ z) (h3 : y ≠ z) : Triple x y z := by
  obtain ⟨_,a,b,c,rfl,hab⟩ := ht
  simp only [mem_insert,mem_singleton] at hx hy hz
  unfold Triple at *
  rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;>
    rcases hz with rfl|rfl|rfl <;> first | contradiction | simp_all only [add_comm]
  all_goals tauto

omit [NeZero N] in
theorem third (ht : Schur T) (hx : x ∈ T) (hy : y ∈ T) (hn : x ≠ y)
    (hu : x ∈ U) (hv : y ∈ U) : ∀ z ∈ T, z ∉ U → z ∈ forced U := by
  intro z hz hh
  have hg := ht.permute hx hy hz hn (fun h => hh (h ▸ hu)) (fun h => hh (h ▸ hv))
  apply mem_biUnion.mpr
  refine ⟨x,hu,mem_biUnion.mpr ⟨y,hv,?_⟩⟩
  simp only [Local.options,mem_insert,mem_singleton]
  rcases hg with h|h|h
  · exact Or.inl h.symm
  · right;right;rw [← h,add_sub_cancel_left]
  right; left
  rw [← h,add_sub_cancel_left]

omit [NeZero N] in
theorem Schur.complete (ht : Schur T) (hh : (T ∩ U).card = 2) (hr : Recipe N r U) :
    Recipe N r (T ∪ U) := by
  have hc : (T \ U).card = 1 := by rw [card_sdiff,ht.1,inter_comm,hh]
  obtain ⟨z,hz⟩ := card_eq_one.mp hc
  obtain ⟨x,y,hn,he⟩ := card_eq_two.mp hh
  have hx : x ∈ T ∩ U := by rw [he];simp
  have hy : y ∈ T ∩ U := by rw [he];simp
  have hv : z ∈ T \ U := by rw [hz];simp
  rw [← sdiff_union_self_eq_union,hz,singleton_union]
  exact Recipe.fixed _ hr (mem_sdiff.mp hv).2 (third ht (mem_inter.mp hx).1
    (mem_inter.mp hy).1 hn (mem_inter.mp hx).2 (mem_inter.mp hy).2 z
    (mem_sdiff.mp hv).1 (mem_sdiff.mp hv).2)

end Generate

end Walk
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Walk
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

open Transport
variable {P Q F : Finset (ZMod N)} {e : Event (ZMod N)}


namespace Generate
variable {U V W T : Finset (ZMod N)} {z : ZMod N} {r h : ℕ}

omit [NeZero N] in
theorem Schur.cheap (ht : Schur T) (hh : (T ∩ U).card = 2) (hu : small (n+1) U) :
    small n (T ∪ U) := by
  obtain ⟨r,hr,h⟩ := hu
  refine ⟨r,ht.complete hh hr,?_⟩
  have := card_union_add_card_inter T U
  have := ht.1
  omega

omit [NeZero N] in
theorem Schur.grow (ht : Schur T) (hh : (T ∩ U).Nonempty) (hu : small n U) :
    small n (T ∪ U) := by
  by_cases h : T ⊆ U
  · rwa [union_eq_right.mpr h]
  by_cases h2 : (T ∩ U).card = 2
  · exact ht.cheap h2 (by obtain ⟨r,hr,h⟩ := hu;exact ⟨r,hr,by omega⟩)
  obtain ⟨x,hx,hn⟩ := not_subset.mp h
  have ht' : (T ∩ U).card < T.card :=
    card_lt_card ⟨inter_subset_left,fun hs => hn (mem_inter.mp (hs hx)).2⟩
  have := ht.1
  have := card_pos.mpr hh
  have hi : (T ∩ insert x U).card = 2 := by
    rw [inter_insert_of_mem hx,card_insert_of_notMem (fun h => hn (mem_inter.mp h).2)]
    omega
  obtain ⟨r,hr,hh⟩ := hu
  rw [show T ∪ U = T ∪ insert x U by ext a;simp;grind]
  refine ⟨r+1,ht.complete hi (Recipe.free _ hr hn),?_⟩
  have he := card_union_add_card_inter T (insert x U)
  rw [card_insert_of_notMem hn] at he
  omega

omit [NeZero N] in
theorem Schur.start (ht : Schur T) : small 1 T := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < T.card by rw [ht.1];decide)
  have h : small 1 {x} := ⟨1,Recipe.free _ Recipe.nil (by simp),by simp⟩
  simpa [hx] using ht.grow (U := {x}) ⟨x,mem_inter.mpr ⟨hx,mem_singleton_self _⟩⟩ h

inductive Grouped (T : Finset (ZMod N)) : Finset (ZMod N) → Prop
  | one {U : Finset (ZMod N)} : Schur U → U ≠ T → Grouped T U
  | join {U V : Finset (ZMod N)} : Grouped T U → Grouped T V →
    (U ∩ V).Nonempty → Grouped T (U ∪ V)

end Generate

end Walk
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Walk
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

open Transport
variable {P Q F : Finset (ZMod N)} {e : Event (ZMod N)}

namespace Generate
variable {U V W T : Finset (ZMod N)} {z : ZMod N} {r h : ℕ}


omit [NeZero N] in
theorem shared (h : (U ∩ V).Nonempty) (hw : V ⊆ W) : (U ∩ W).Nonempty := by
  obtain ⟨x,hx⟩ := h
  exact ⟨x,mem_inter.mpr ⟨(mem_inter.mp hx).1,hw (mem_inter.mp hx).2⟩⟩

omit [NeZero N] in
theorem Grouped.grow (h : Grouped T U) (hh : (U ∩ W).Nonempty) (hw : small n W) :
    small n (U ∪ W) := by
  induction h generalizing W with
  | one hu _ => exact hu.grow hh hw
  | @join U V _ _ huv iu iv =>
    rw [union_inter_distrib_right,union_nonempty] at hh
    rcases hh with hu|hv
    · rw [union_comm U V,union_assoc]
      exact iv (shared (by rw [inter_comm];exact huv) subset_union_left) (iu hu hw)
    rw [union_assoc]
    exact iu (shared huv subset_union_left) (iv hv hw)

omit [NeZero N] in
theorem Grouped.start (h : Grouped T U) : small 1 U := by
  induction h with
  | one hu _ => exact hu.start
  | join hu _ hv _ ih => exact hu.grow hv ih

omit [NeZero N] in
theorem Grouped.cheap (h : Grouped T U) (ht : Schur T) (hh : 2 ≤ (T ∩ U).card) :
    small 0 (T ∪ U) := by
  induction h with
  | @one U hu hn =>
    have he : (T ∩ U).card < U.card := by
      apply card_lt_card
      exact ⟨inter_subset_right,fun hs => hn (eq_of_subset_of_card_le
        (fun _ h => (mem_inter.mp (hs h)).1) (by rw [hu.1,ht.1]))⟩
    rw [hu.1] at he
    exact ht.cheap (by omega) hu.start
  | @join U V hu hv huv iu iv =>
    by_cases h1 : 2 ≤ (T ∩ U).card
    · rw [union_comm U V,← union_assoc,union_comm T V,union_assoc]
      exact hv.grow (shared (by rw [inter_comm];exact huv) subset_union_right) (iu h1)
    by_cases h2 : 2 ≤ (T ∩ V).card
    · rw [← union_assoc,union_comm T U,union_assoc]
      exact hu.grow (shared huv subset_union_right) (iv h2)
    have h3 : (T ∩ (U ∪ V)).card = 2 := by
      rw [inter_union_distrib_left] at hh ⊢
      have := card_union_le (T ∩ U) (T ∩ V)
      omega
    exact ht.cheap h3 (hu.grow huv hv.start)

end Generate

end Walk
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Walk
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

open Transport
variable {P Q F : Finset (ZMod N)} {e : Event (ZMod N)}

namespace Generate
variable {U V W T : Finset (ZMod N)} {z : ZMod N} {r h : ℕ}

open Arc
variable {a b c : Dart N} {u v l : List (Dart N)}

theorem fresh_distinct (hl : fresh s (a::(u ++ [b]))) :
    a.src ≠ b.dst := by
  have hc := (hl.cut (by simp)).2
  have ha := hl.1.member (show a ∈ a::(u ++ [b]) from List.mem_cons_self)
  have hb := hl.1.member (show b ∈ a::(u ++ [b]) by simp)
  intro he
  have he' : b.dst ∈ labels (u ++ [b]) := by rw [labels_snoc];exact mem_union_right _ hb.ends.2.1
  rw [← he] at he'
  have hi := mem_inter.mpr ⟨ha.ends.1,he'⟩
  rw [hc] at hi
  exact ha.ends.2.2 (mem_singleton.mp hi)

theorem first_last_ne (h : critical s (a :: (u ++ [b]))) (hl : legal s (a :: (u ++ [b]))) :
    a.bag ≠ b.bag := by
  by_cases hn : u = []
  · subst u;rw [legal] at hl;exact (hl.2.1 b rfl).2
  obtain ⟨hp,ht,_,_⟩ := h.parts hl
  obtain ⟨hf,ha⟩ := hp.cut hn
  have hb := (ht.snoc hn).2
  intro he
  rw [he,hb] at ha
  have he' := singleton_inj.mp ha
  obtain ⟨c,u,rfl⟩ := List.exists_cons_of_ne_nil hn
  rw [legal] at hl
  have hc := (hl.2.1 c (by simp)).1
  by_cases hu : u = []
  · subst u
    have hh := ht.1
    rw [List.cons_append,List.nil_append,legal] at hh
    exact (hf.1.member List.mem_cons_self).ends.2.2
      (hc.symm.trans (he'.symm.trans (hh.2.1 b rfl).1.symm))
  have hv := ht.1

  rw [← List.dropLast_append_getLast hu] at hf hv
  have hd : legal s ((c :: u.dropLast) ++ u.getLast hu :: [b]) := by
    rw [← List.cons_append,List.append_assoc] at hv
    exact hv
  exact fresh_distinct hf (hc.symm.trans (he'.symm.trans hd.middle.1.symm))

theorem first_ne (h : critical s (a :: (u ++ [b]))) (hl : legal s (a :: (u ++ [b])))
    (hc : c ∈ u ++ [b]) : a.bag ≠ c.bag := by
  rcases List.mem_append.mp hc with hc|hc
  · obtain ⟨z,hz,_,hn,_,_⟩ := h.share hl
    intro he
    rw [he] at hz
    exact hn (mem_biUnion.mpr ⟨c,List.mem_toFinset.mpr hc,hz⟩)
  obtain rfl : c = b := by simpa using hc
  exact first_last_ne h hl

end Generate

end Walk
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Walk
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

open Transport
variable {P Q F : Finset (ZMod N)} {e : Event (ZMod N)}


namespace Generate
variable {U V W T : Finset (ZMod N)} {z : ZMod N} {r h : ℕ}
open Arc
variable {a b c : Dart N} {u v l : List (Dart N)}

def fills (s : Finset (ZMod N)) (a : Dart N) (T : Finset (ZMod N)) :=
  Schur T ∧ T \ s = a.bag ∧ a.bag ⊆ available s ∧ ∀ x ∈ T, clean s x

theorem exists_fill (hv : valid s a) (hs : SafeRows s {a.src}) (ht : SafeRows s {a.dst}) :
    ∃ T, fills s a T := by
  obtain ⟨x,F,y⟩ := a
  obtain ⟨hx,hy,hv⟩ := hv
  have h1 := (mem_filter.mp hx).1
  have h2 := (mem_filter.mp hy).1
  have h3 := (mem_available.mp h1).1
  have h4 := (mem_available.mp h2).1
  obtain ⟨hx',hc,hd⟩ := hs x (mem_singleton_self _)
  have hy' := (ht y (mem_singleton_self _)).1
  change x ∈ available s at h1
  change y ∈ available s at h2
  change x ∉ s at h3
  change y ∉ s at h4
  obtain ⟨_,hn,hh⟩ := mem_filter.mp hv
  change x ≠ y at hn
  dsimp only at hh
  rcases hh with ⟨hg,rfl⟩|⟨z,hz,rfl⟩
  · have hg' : Conflict s x y := by unfold Conflict;tauto
    obtain ⟨h5,h6,h7⟩ := hd y h2 hn hg'
    obtain ⟨z,hz,hl⟩ := ((link_conflict h1 h2 hn).mp hg').resolve_right (by tauto)
    have hz' := h7 z hz hl
    obtain ⟨_,hzy,_,_,hzx,_,he⟩ := mem_filter.mp hl
    change z + y = x ∨ z + x = y ∨ y + x = z at he
    change z ≠ y at hzy
    change z ≠ x at hzx
    refine ⟨{x,y,z},⟨by simp [hn,Ne.symm hzx,Ne.symm hzy],x,y,z,rfl,?_⟩,?_,?_,?_⟩
    · unfold Triple;rw [add_comm x y,add_comm x z,add_comm y z];tauto
    · ext w;simp;grind
    · exact insert_subset h1 (singleton_subset_iff.mpr h2)
    · simp [hx',hy',hz']
  obtain ⟨hz,hxy,hxz,hyz,he⟩ := mem_filter.mp hz
  have ht' := (mem_filter.mp hz).1
  have ht'' := (mem_available.mp ht').1
  have hz' := hc {y,z} (Or.inr ⟨y,h2,z,ht',hxy,hxz,hyz,he,rfl⟩) z (by simp)
  refine ⟨{x,y,z},⟨by simp [hn,hxz,hyz],x,y,z,rfl,he⟩,?_,?_,?_⟩
  · ext w;simp;grind
  · exact insert_subset h1 (insert_subset h2 (singleton_subset_iff.mpr ht'))
  simp [hx',hy',hz']

def fill (s : Finset (ZMod N)) (a : Dart N) :=
  if h : ∃ T, fills s a T then h.choose else ∅

theorem fill_ok (hv : valid s a) (hs : SafeRows s {a.src}) (ht : SafeRows s {a.dst}) :
    fills s a (fill s a) := by
  unfold fill
  split
  next h => exact h.choose_spec
  next h => exact False.elim (h (exists_fill hv hs ht))

end Generate

end Walk
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Walk
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

open Transport
variable {P Q F : Finset (ZMod N)} {e : Event (ZMod N)}

namespace Generate
variable {U V W T : Finset (ZMod N)} {z : ZMod N} {r h : ℕ}

open Arc
variable {a b c : Dart N} {u v l : List (Dart N)}

def full (s : Finset (ZMod N)) (u : List (Dart N)) := u.toFinset.biUnion (fill s)

theorem fills.subset (h : fills s a T) : a.bag ⊆ T := by
  rw [← h.2.1]
  exact sdiff_subset

theorem filled (hl : legal s u) (hs : Arc.safe s u) (ha : a ∈ u) :
    fills s a (fill s a) := fill_ok (hl.member ha) (hs _ ha).1 (hs _ ha).2

theorem full_cons : full s (a::u) = fill s a ∪ full s u := by
  simp [full]

theorem labels_sub (hl : legal s u) (hs : Arc.safe s u) :
    labels u ⊆ full s u := by
  intro z hz
  obtain ⟨a,ha,he⟩ := mem_biUnion.mp hz
  exact mem_biUnion.mpr ⟨a,ha,(filled hl hs (List.mem_toFinset.mp ha)).subset he⟩

theorem labels_eq (hl : legal s u) (hs : Arc.safe s u) :
    full s u \ s = labels u := by
  ext z
  constructor
  · intro hz
    obtain ⟨hz,hn⟩ := mem_sdiff.mp hz
    obtain ⟨a,ha,he⟩ := mem_biUnion.mp hz
    exact mem_biUnion.mpr ⟨a,ha,by
      rw [← (filled hl hs (List.mem_toFinset.mp ha)).2.1];exact mem_sdiff.mpr ⟨he,hn⟩⟩
  intro hz
  refine mem_sdiff.mpr ⟨labels_sub hl hs hz,?_⟩
  obtain ⟨a,ha,he⟩ := mem_biUnion.mp hz
  exact (mem_available.mp ((filled hl hs (List.mem_toFinset.mp ha)).2.2.1 he)).1

theorem grouped (hl : legal s u) (hs : Arc.safe s u) (hn : u ≠ [])
    (h : ∀ a ∈ u, fill s a ≠ T) : Grouped T (full s u) := by
  induction u with
  | nil => contradiction
  | cons a u ih =>
    have he := filled hl hs (a := a) List.mem_cons_self
    have hf : Grouped T (fill s a) := .one he.1 (h _ List.mem_cons_self)
    rw [full_cons]
    by_cases hu : u = []
    · simpa [hu,full] using hf
    rw [legal] at hl
    have ht : Arc.safe s u := fun b hb => hs b (List.mem_cons_of_mem _ hb)
    apply Grouped.join hf (ih hl.2.2 ht hu (fun b hb => h b (List.mem_cons_of_mem _ hb)))
    refine ⟨a.dst,mem_inter.mpr ⟨he.subset hl.1.ends.2.1,labels_sub hl.2.2 ht ?_⟩⟩
    obtain ⟨b,u,rfl⟩ := List.exists_cons_of_ne_nil hu
    rw [labels_cons,(hl.2.1 b rfl).1]
    exact mem_union_left _ (hl.2.2.member List.mem_cons_self).ends.1

end Generate

end Walk
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Walk
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

open Transport
variable {P Q F : Finset (ZMod N)} {e : Event (ZMod N)}

namespace Generate
variable {U V W T : Finset (ZMod N)} {z : ZMod N} {r h : ℕ}

open Arc
variable {a b c : Dart N} {u v l : List (Dart N)}

theorem compress (h : critical s (a :: (u ++ [b]))) (hl : legal s (a :: (u ++ [b]))) :
    small 0 (full s (a :: (u ++ [b]))) := by
  obtain ⟨_,ht,hs,_⟩ := h.parts hl
  have ha := filled hl hs (a := a) List.mem_cons_self
  have hg : Grouped (fill s a) (full s (u ++ [b])) := by
    refine grouped ht.1 ht.2.1 (by simp) ?_
    intro c hc he
    apply first_ne h hl hc
    rw [← ha.2.1,← (filled ht.1 ht.2.1 hc).2.1,he]
  rw [full_cons]
  apply hg.cheap ha.1
  have hi : 2 ≤ (a.bag ∩ labels (u ++ [b])).card := by
    have hh := (h.parts hl).2.2.2
    rw [labels_cons,size_cons] at hh
    have he := ht.2.2
    have hu := card_union_add_card_inter a.bag (labels (u ++ [b]))
    have hc := (hl.member List.mem_cons_self).size
    omega
  exact hi.trans (card_le_card (inter_subset_inter ha.subset (labels_sub ht.1 ht.2.1)))

theorem seed_info (hu : u ∈ seeds s (n+2)) :
    legal s u ∧ Arc.safe s u ∧ small 0 (full s u) := by
  obtain ⟨hu,h⟩ := mem_filter.mp hu
  obtain ⟨hl,hv⟩ := mem_paths.mp hu
  cases u with
  | nil => simp at hl
  | cons a u =>
    have hn : u ≠ [] := by rintro rfl;simp at hl
    rw [← List.dropLast_append_getLast hn] at h hv ⊢
    exact ⟨hv,(h.parts hv).2.2.1,compress h hv⟩

theorem distinct_signs (hl : legal s u) (hs : Arc.safe s u) (hx : x ∈ full s u) :
    -x ∉ full s u := by
  obtain ⟨a,ha,he⟩ := mem_biUnion.mp hx
  obtain ⟨_,hn,hq⟩ := (filled hl hs (List.mem_toFinset.mp ha)).2.2.2 x he
  intro hv
  obtain ⟨b,hb,hf⟩ := mem_biUnion.mp hv
  have hg := filled hl hs (List.mem_toFinset.mp hb)
  exact hq (hg.2.2.1 (by rw [← hg.2.1];exact mem_sdiff.mpr ⟨hf,hn⟩))

theorem full_card (hl : legal s u) (hs : Arc.safe s u) :
    (full s u).card ≤ 3*u.length := by
  induction u with
  | nil => simp [full]
  | cons a u ih =>
    rw [full_cons,List.length_cons]
    have he := (filled hl hs (a := a) List.mem_cons_self).1.1
    rw [legal] at hl
    apply (card_union_le _ _).trans
    have := ih hl.2.2 (fun b hb => hs b (List.mem_cons_of_mem _ hb))
    omega

end Generate

end Walk
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Walk
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

open Transport
variable {P Q F : Finset (ZMod N)} {e : Event (ZMod N)}

namespace Generate
variable {U V W T : Finset (ZMod N)} {z : ZMod N} {r h : ℕ}


theorem union_limit {ι κ : Type} [DecidableEq κ] {S : Finset ι} {f : ι → Finset κ}
    (h : ∀ i ∈ S, (f i).card ≤ n) : (S.biUnion f).card ≤ S.card*n := by
  apply card_biUnion_le.trans
  simpa using sum_le_sum h

omit [NeZero N] in
theorem forced_card (hu : U.card ≤ h) : (forced U).card ≤ 3*h^2 := by
  have ho : ∀ x y : ZMod N, (Local.options x y).card ≤ 3 :=
    fun x y => (card_insert_le _ _).trans
      (Nat.add_le_add_right ((card_insert_le _ _).trans (by simp)) _)
  apply (union_limit (n := U.card*3) (fun x _ =>
    union_limit (fun y _ => ho x y))).trans
  rw [← mul_assoc,← sq,mul_comm]
  gcongr

def plans (N : ℕ) [NeZero N] (n r : ℕ) := univ.filter (fun U : Finset (ZMod N) =>
  U.card = n ∧ ∃ k ≤ r, Recipe N k U)

theorem mem_plans : U ∈ plans N n r ↔ U.card = n ∧ ∃ k ≤ r, Recipe N k U := by
  simp [plans]

def forcedNext (N : ℕ) [NeZero N] (n r : ℕ) :=
  (plans N n r).biUnion fun U => (forced U).image fun x => insert x U
def freeNext (N : ℕ) [NeZero N] (n r : ℕ) :=
  (plans N n r).biUnion fun U => univ.image fun x => insert x U

theorem expand_recipe (hu : U ∈ plans N (n+1) r) :
    U ∈ forcedNext N n r ∨ ∃ k, r = k+1 ∧ U ∈ freeNext N n k := by
  obtain ⟨hh,k,hk,hr⟩ := mem_plans.mp hu
  cases hr with
  | nil => simp at hh
  | @free i V x hi hx =>
    rw [card_insert_of_notMem hx] at hh
    exact Or.inr ⟨r-1,by omega,mem_biUnion.mpr ⟨V,
      mem_plans.mpr ⟨by omega,i,by omega,hi⟩,mem_image.mpr ⟨x,mem_univ _,rfl⟩⟩⟩
  | @fixed i V x hi hx hf =>
    rw [card_insert_of_notMem hx] at hh
    exact Or.inl (mem_biUnion.mpr ⟨V,mem_plans.mpr ⟨by omega,k,hk,hi⟩,
      mem_image.mpr ⟨x,hf,rfl⟩⟩)

theorem forced_next (hn : n ≤ h) :
    (forcedNext N n r).card ≤ (plans N n r).card*(3*h^2) :=
  union_limit fun _ hu => card_image_le.trans (forced_card ((mem_plans.mp hu).1.trans_le hn))

theorem free_next :
    (freeNext N n r).card ≤ (plans N n r).card*N :=
  union_limit fun _ _ => card_image_le.trans (by simp [ZMod.card])

end Generate

end Walk
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Walk
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

open Transport
variable {P Q F : Finset (ZMod N)} {e : Event (ZMod N)}


namespace Generate
variable {U V W T : Finset (ZMod N)} {z : ZMod N} {r h : ℕ}

theorem plan_count (hn : n ≤ h) (r : ℕ) :
    (plans N n r).card ≤ (1+3*h^2)^n * N^r := by
  induction n generalizing r with
  | zero =>
    have hu : plans N 0 r ⊆ {∅} := fun _ hu =>
      mem_singleton.mpr (card_eq_zero.mp (mem_plans.mp hu).1)
    apply (card_le_card hu).trans
    simp only [card_singleton,pow_zero,one_mul]
    exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (NeZero.ne N))
  | succ n ih =>
    have hn' : n ≤ h := by omega
    have hf := (forced_next (N := N) (r := r) hn').trans
      (Nat.mul_le_mul_right _ (ih hn' r))
    cases r with
    | zero =>
      have hu : plans N (n+1) 0 ⊆ forcedNext N n 0 := by
        intro U hU
        simpa using expand_recipe hU
      apply ((card_le_card hu).trans hf).trans
      rw [pow_succ]
      simp only [pow_zero,mul_one]
      exact Nat.mul_le_mul_left _ (by omega)
    | succ r =>
      have hu : plans N (n+1) (r+1) ⊆ forcedNext N n (r+1) ∪ freeNext N n r := by
        intro U hU
        simpa using expand_recipe hU
      apply ((card_le_card hu).trans (card_union_le _ _)).trans
      apply (Nat.add_le_add hf (free_next.trans (Nat.mul_le_mul_right _ (ih hn' r)))).trans
      exact le_of_eq (by ring)

def catalog (N : ℕ) [NeZero N] (n : ℕ) :=
  (plans N n (n/2)).filter (fun U => ∀ x ∈ U, -x ∉ U)

theorem catalog_card (hn : n ≤ h) :
    (catalog N n).card ≤ (1+3*h^2)^n * N^(n/2) :=
  (card_filter_le _ _).trans (plan_count hn _)

theorem catalog_mem (hu : small 0 U) (hs : ∀ x ∈ U, -x ∉ U) :
    U ∈ catalog N U.card := by
  obtain ⟨r,hr,he⟩ := hu
  exact mem_filter.mpr ⟨mem_plans.mpr ⟨rfl,r,by omega,hr⟩,hs⟩

end Generate

end Walk
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Walk
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

open Transport
variable {P Q F : Finset (ZMod N)} {e : Event (ZMod N)}


namespace Generate
variable {U V W T : Finset (ZMod N)} {z : ZMod N} {r h : ℕ}
open Arc
variable {a b c : Dart N} {u v l : List (Dart N)}

def draw (U : Finset (ZMod N)) : Finset (Dart N) :=
  U.biUnion fun x => U.biUnion fun y => U.image fun z => ⟨x,{x,y,z},y⟩

omit [NeZero N] in
theorem draw_card (U : Finset (ZMod N)) : (draw U).card ≤ U.card^3 := by
  apply (union_limit (n := U.card*U.card) (fun x _ =>
    union_limit (fun y _ => card_image_le))).trans
  exact le_of_eq (by ring)

theorem valid_draw (ha : valid s a) (hs : a.bag ⊆ U) : a ∈ draw U := by
  have hx := hs ha.ends.1
  have hy := hs ha.ends.2.1
  refine mem_biUnion.mpr ⟨a.src,hx,mem_biUnion.mpr ⟨a.dst,hy,?_⟩⟩
  obtain ⟨_,_,he⟩ := mem_filter.mp ha.2.2
  rcases he with ⟨_,hh⟩|⟨z,_,hh⟩
  · exact mem_image.mpr ⟨a.dst,hy,by rw [insert_eq_of_mem (mem_singleton_self _),← hh]⟩
  exact mem_image.mpr ⟨z,hs (by rw [hh];simp),by rw [← hh]⟩

def strings (U : Finset (ZMod N)) : ℕ → Finset (List (Dart N))
  | 0 => {[]}
  | n+1 => (draw U ×ˢ strings U n).image (fun p => p.1 :: p.2)

omit [NeZero N] in
theorem strings_card (U : Finset (ZMod N)) (n : ℕ) :
    (strings U n).card ≤ (U.card^3)^n := by
  induction n with
  | zero => simp [strings]
  | succ n ih =>
    rw [strings,pow_succ']
    apply card_image_le.trans
    rw [card_product]
    exact Nat.mul_le_mul (draw_card _) ih

theorem strings_mem (hl : legal s u) (hu : labels u ⊆ U) : u ∈ strings U u.length := by
  induction u with
  | nil => simp [strings]
  | cons a u ih =>
    rw [labels_cons,union_subset_iff] at hu
    rw [legal] at hl
    rw [List.length_cons,strings]
    exact mem_image.mpr ⟨⟨a,u⟩,mem_product.mpr ⟨valid_draw hl.1 hu.1,ih hl.2.2 hu.2⟩,rfl⟩

end Generate

end Walk
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Walk
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

open Transport
variable {P Q F : Finset (ZMod N)} {e : Event (ZMod N)}

namespace Generate
variable {U V W T : Finset (ZMod N)} {z : ZMod N} {r h : ℕ}

open Arc
variable {a b c : Dart N} {u v l : List (Dart N)}

def premium (d C : ℝ) (m : ℕ) := 4*C^2*(1+beta d m*d)

omit [NeZero m] in
theorem step_cost (hd : 0 < d) (ha : valid s a) :
    mass d C m a.bag * d^(a.bag.card-1) ≤ premium d C m := by
  have hc := ha.size
  have hb := beta_nonneg hd m
  unfold mass premium
  rcases (show a.bag.card = 2 ∨ a.bag.card = 3 by omega) with h|h
  · rw [h]
    norm_num
    field_simp
    nlinarith [show 0 ≤ C^2*(beta d m*d) by positivity]
  rw [h]
  norm_num
  field_simp
  nlinarith

omit [NeZero m] in
theorem walk_cost (hd : 0 < d) (hl : legal s u) :
    Arc.weight d C m u * d^(Arc.size u) ≤ premium d C m ^ u.length := by
  induction u with
  | nil => simp [Arc.weight,Arc.size]
  | cons a u ih =>
    rw [legal] at hl
    rw [size_cons,weight_cons,pow_add,mul_mul_mul_comm,List.length_cons,pow_succ']
    have hb := beta_nonneg hd m
    exact mul_le_mul (step_cost hd hl.1) (ih hl.2.2)
      (mul_nonneg (Arc.weight_nonneg hd _) (by positivity)) (by unfold premium;positivity)

def ticket (d : ℝ) (U X : Finset (ZMod N)) (s : Finset (ZMod N)) :=
  (1/d)^(U \ X).card * indicator (fun s => X ⊆ s ∧ U \ X ⊆ available s) s

def prize (d : ℝ) (U s : Finset (ZMod N)) :=
  ∑ X ∈ U.powerset, ticket d U X s

theorem ticket_pos (hd : 0 < d) (U X s : Finset (ZMod N)) : 0 ≤ ticket d U X s := by
  unfold ticket indicator;split <;> positivity

theorem prize_pos (hd : 0 < d) (U s : Finset (ZMod N)) : 0 ≤ prize d U s :=
  sum_nonneg fun _ _ => ticket_pos hd _ _ _

end Generate

end Walk
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Walk
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

open Transport
variable {P Q F : Finset (ZMod N)} {e : Event (ZMod N)}


namespace Generate
variable {U V W T : Finset (ZMod N)} {z : ZMod N} {r h : ℕ}
open Arc
variable {a b c : Dart N} {u v l : List (Dart N)}

theorem support_price (hd : 0 < d) (hl : legal s u) (hs : Arc.safe s u) :
    (1/d)^(labels u).card ≤ prize d (full s u) s := by
  let U := full s u
  let X := U ∩ s
  have he : U \ X = labels u := by
    rw [← labels_eq hl hs]
    ext z
    simp only [U,X,mem_sdiff,mem_inter]
    tauto
  have hq : X ⊆ s ∧ U \ X ⊆ available s := by
    refine ⟨inter_subset_right,?_⟩
    rw [he]
    intro z hz
    obtain ⟨a,ha,hz⟩ := mem_biUnion.mp hz
    exact (filled hl hs (List.mem_toFinset.mp ha)).2.2.1 hz
  have hh : ticket d U X s = (1/d)^(labels u).card := by
    unfold ticket indicator
    split
    · rw [he,mul_one]
    next h => exact False.elim (h hq)
  rw [← hh]
  exact single_le_sum (fun Y _ => ticket_pos hd U Y s)
    (mem_powerset.mpr (show X ⊆ U from inter_subset_left))

omit [NeZero m] in
theorem seed_price (hd : 1 ≤ d) (hu : u ∈ seeds s (n+2)) :
    Arc.weight d C m u ≤ premium d C m ^ (n+2) * prize d (full s u) s := by
  have hd' : 0 < d := by linarith
  have hb := beta_nonneg hd' m
  obtain ⟨hl,hs,_⟩ := seed_info hu
  have he := (mem_paths.mp (mem_filter.mp hu).1).1
  have hw := walk_cost (C := C) (m := m) hd' hl
  rw [he] at hw
  have hh : (labels u).card ≤ Arc.size u :=
    (mem_filter.mp hu).2.1.resolve_left (not_not.mpr hs)
  apply le_trans _ (mul_le_mul_of_nonneg_left (support_price hd' hl hs)
    (by unfold premium;positivity))
  rw [div_pow,one_pow,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hd hh) (Arc.weight_nonneg hd' _)).trans hw

end Generate

end Walk
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Walk
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

open Transport
variable {P Q F : Finset (ZMod N)} {e : Event (ZMod N)}

namespace Generate
variable {U V W T : Finset (ZMod N)} {z : ZMod N} {r h : ℕ}

open Arc
variable {a b c : Dart N} {u v l : List (Dart N)}

theorem cat_size (hu : U ∈ catalog N h) : U.card = h :=
  (mem_plans.mp (mem_filter.mp hu).1).1

set_option maxHeartbeats 800000 in
omit [NeZero m] in
theorem seed_sum (hd : 1 ≤ d) (hn : 3*(n+2) ≤ h) :
    seedCost s (n+2) d C m ≤
      premium d C m ^ (n+2) * ((h:ℝ)^3)^(n+2) *
        ∑ k ∈ range (h+1), ∑ U ∈ catalog N k, prize d U s := by
  have hd' : 0 < d := by linarith
  have hb := beta_nonneg hd' m
  have hr : ∀ u ∈ seeds s (n+2), (full s u).card ∈ range (h+1) := by
    intro u hu
    obtain ⟨hl,hs,_⟩ := seed_info hu
    have he := full_card hl hs
    rw [(mem_paths.mp (mem_filter.mp hu).1).1] at he
    exact mem_range.mpr (Nat.lt_succ_of_le (he.trans hn))
  unfold seedCost
  rw [← sum_fiberwise_of_maps_to (g := fun u => (full s u).card) hr,mul_sum]
  apply sum_le_sum
  intro k hk
  let L := (seeds s (n+2)).filter (fun u => (full s u).card = k)
  have he : ∀ u ∈ L, full s u ∈ catalog N k := by
    intro u hu
    obtain ⟨hu,he⟩ := mem_filter.mp hu
    obtain ⟨hl,hs,hc⟩ := seed_info hu
    rw [← he]
    exact catalog_mem hc (fun _ hx => distinct_signs hl hs hx)
  rw [← sum_fiberwise_of_maps_to (g := full s) he,mul_sum]
  apply sum_le_sum
  intro U hU
  let Z := L.filter (fun u => full s u = U)
  have hs : Z ⊆ strings U (n+2) := by
    intro u hu
    obtain ⟨hv,heq⟩ := mem_filter.mp hu;rw [← heq]
    have hh : u ∈ seeds s (n+2) := (mem_filter.mp hv).1
    obtain ⟨hl,hs,_⟩ := seed_info (n := n) (s := s) hh
    rw [← (mem_paths.mp (mem_filter.mp hh).1).1]
    exact strings_mem hl (labels_sub hl hs)
  apply le_trans (sum_le_sum (g := fun _ => premium d C m ^ (n+2) * prize d U s) ?_)
  · rw [sum_const,nsmul_eq_mul,← mul_assoc,mul_comm (Z.card:ℝ)]
    have hc : (Z.card:ℝ) ≤ ((h:ℝ)^3)^(n+2) := by
      have hle := (cat_size hU).trans_le (Nat.le_of_lt_succ (mem_range.mp hk))
      exact_mod_cast (card_le_card hs).trans ((strings_card U _).trans
        (Nat.pow_le_pow_left (Nat.pow_le_pow_left hle _) _))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc
      (by unfold premium;positivity)) (prize_pos hd' _ _)
  intro u hu
  obtain ⟨hv,heq⟩ := mem_filter.mp hu;rw [← heq]
  exact seed_price (n := n) (s := s) hd (mem_filter.mp hv).1

end Generate

end Walk
end
end Response.SumFree
