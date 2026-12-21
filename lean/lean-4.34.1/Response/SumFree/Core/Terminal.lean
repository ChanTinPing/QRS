module

public import Response.SumFree.Core.Rows
@[expose] public section

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Witness
variable {x y : ZMod N}

omit [NeZero N] in
theorem antipodal (hx : x ≠ -x) :
    coeff ({-x,x} : Finset (ZMod N)) ∅ = 4 := by
  unfold coeff
  rw [sum_insert (by simpa using Ne.symm hx),sum_singleton]
  norm_num [orbitWeight]

omit [NeZero N] in
theorem single (hx : x ≠ -x) : coeff ({x} : Finset (ZMod N)) ∅ = 3 := by
  simp [coeff,orbitWeight,Ne.symm hx]

omit [NeZero N] in
theorem mixed (hx : x ≠ -x) (hy : y ≠ -y) (h1 : y ≠ x) (h2 : y ≠ -x) :
    coeff ({-x,x} ∪ {y} : Finset (ZMod N)) ∅ = 7 := by
  rw [coeff_union,antipodal hx,single hy]
  · norm_num
  intro z hz w hw
  obtain rfl := mem_singleton.mp hw
  rcases mem_insert.mp hz with rfl|hh
  · rw [neg_neg];exact ⟨Ne.symm h2,Ne.symm h1⟩
  have := mem_singleton.mp hh
  subst z
  exact ⟨Ne.symm h1,Ne.symm h2⟩

def singles (N : ℕ) [NeZero N] := univ.filter (fun x : ZMod N => x ≠ -x)

theorem Y_regular (N : ℕ) [NeZero N] :
    Regular (fun x => {-x}) (fun x => {x}) (singles N) 1 4 := by
  constructor
  · intro i _
    simp only [labels,singleton_union]
    exact (card_insert_le _ _).trans (by simp)
  · intro i _
    exact ⟨i,mem_union_right _ (mem_singleton_self _)⟩
  · intro i _
    simp
  · intro i hi
    simpa [labels] using antipodal (mem_filter.mp hi).2
  intro x
  apply le_trans (b := ({-x,x} : Finset (ZMod N)).card)
  · apply card_le_card
    intro i hi
    have h := (mem_filter.mp hi).2
    simp only [labels,mem_union,mem_singleton] at h
    rcases h with h|h
    · simp [h]
    simp [h]
  exact (card_insert_le _ _).trans (by simp)

theorem Y_count (s : Finset (ZMod N)) :
    (available s \ ordinarySet s).card ≤
      (hits (fun x => {-x}) (fun x => {x}) (singles N) s).card + 2 := by
  apply le_trans _ (Nat.add_le_add_left (fixed_card N) _)
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro x hx
  obtain ⟨ha,hb⟩ := mem_sdiff.mp hx
  by_cases he : x = -x
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,he⟩)
  have hn : -x ∈ s := by
    by_contra hn
    exact hb (mem_filter.mpr ⟨ha,he,hn⟩)
  exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,he⟩,
    singleton_subset_iff.mpr hn,singleton_subset_iff.mpr ha⟩)

end Witness

end Auxiliary
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Witness
def translates (x : ZMod N) := univ.filter (fun y =>
  (y-x) ≠ -(y-x) ∧ y ≠ -y ∧ y ≠ y-x ∧ y ≠ -(y-x))

theorem V_regular (x : ZMod N) :
    Regular (fun y => {-(y-x),y-x}) (fun y => {y}) (translates x) 2 7 := by
  constructor
  · intro i _
    apply (card_union_le _ _).trans
    exact Nat.add_le_add ((card_insert_le _ _).trans (by simp : ({i-x}:Finset _).card+1 ≤ 2))
      (by simp : ({i}:Finset _).card ≤ 1)
  · intro i _
    exact ⟨i,mem_union_right _ (mem_singleton_self _)⟩
  · intro i hi
    have h := (mem_filter.mp hi).2.1
    rw [card_insert_of_notMem (by simpa using Ne.symm h),card_singleton]
  · intro i hi
    obtain ⟨_,h,h',h1,h2⟩ := mem_filter.mp hi
    exact mixed h h' h1 h2
  intro z
  apply le_trans (b := ({x-z,z+x,z} : Finset (ZMod N)).card)
  · apply card_le_card
    intro i hi
    have h := (mem_filter.mp hi).2
    simp only [labels,mem_union,mem_insert,mem_singleton] at h ⊢
    rcases h with (h|h)|h
    · left;rw [h];abel
    · right;left;rw [h];abel
    exact Or.inr (Or.inr h.symm)
  apply (card_insert_le _ _).trans
  have := card_insert_le (z+x) ({z}:Finset _)
  rw [card_singleton] at this
  omega

theorem V_count (x : ZMod N) (s : Finset (ZMod N)) :
    (plusRow s x ∩ minusRow s x).card ≤
      (hits (fun y => {-(y-x),y-x}) (fun y => {y}) (translates x) s).card + 4 := by
  let W := (fixed N).image (fun z => z+x)
  have hw : W.card ≤ 2 := card_image_le.trans (fixed_card N)
  have he : (fixed N ∪ W).card ≤ 4 := (card_union_le _ _).trans
    (Nat.add_le_add (fixed_card N) hw)
  apply le_trans _ (Nat.add_le_add_left he _)
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro y hy
  obtain ⟨ha,hb⟩ := mem_inter.mp hy
  obtain ⟨hq,hv⟩ := mem_filter.mp ha
  have hn : -(y-x) ∈ s := by rw [neg_sub];exact (mem_filter.mp hb).2
  by_cases h : y-x = -(y-x)
  · exact mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨y-x,
      mem_filter.mpr ⟨mem_univ _,h⟩,sub_add_cancel _ _⟩))
  by_cases h' : y = -y
  · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h'⟩))
  have h1 : y ≠ y-x := by intro he;exact (mem_available.mp hq).1 (he.symm ▸ hv)
  have h2 : y ≠ -(y-x) := by intro he;exact (mem_available.mp hq).1 (he.symm ▸ hn)
  exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h,h',h1,h2⟩,
    insert_subset hn (singleton_subset_iff.mpr hv),singleton_subset_iff.mpr hq⟩)

end Witness

end Auxiliary
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Witness
def pairs (x : ZMod N) :=
  (link x).filter (fun p => p.1 ≠ -p.1 ∧ p.2 ≠ -p.2 ∧ p.2 ≠ p.1 ∧ p.2 ≠ -p.1)

theorem K_regular (x : ZMod N) :
    Regular (fun p => {-p.1}) (fun p => {p.1,p.2}) (pairs x) 1 7 := by
  constructor
  · intro i _
    apply (card_union_le _ _).trans
    simp only [card_singleton]
    have h := card_insert_le i.1 ({i.2} : Finset _)
    rw [card_singleton] at h
    omega
  · intro i _
    exact ⟨i.1,mem_union_right _ (mem_insert_self _ _)⟩
  · intro i _
    simp
  · intro i hi
    obtain ⟨_,h,h',h1,h2⟩ := mem_filter.mp hi
    simpa [labels,insert_comm] using mixed h h' h1 h2
  intro z
  let F := fun y => (link x).filter (fun p => p.1=y)
  let S := fun y => (link x).filter (fun p => p.2=y)
  apply le_trans (b := (F (-z) ∪ (F z ∪ S z)).card)
  · apply card_le_card
    intro i hi
    obtain ⟨hp,he⟩ := mem_filter.mp hi
    have hl := (mem_filter.mp hp).1
    simp only [labels,mem_union,mem_singleton,mem_insert] at he
    rcases he with h|h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨hl,by rw [h,neg_neg]⟩)
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hl,h.symm⟩))
    exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hl,h.symm⟩))
  exact (card_union_le _ _).trans (Nat.add_le_add (link_fiber _ _)
    ((card_union_le _ _).trans (Nat.add_le_add (link_fiber _ _) (link_snd _ _))))

theorem K_count (x : ZMod N) (s : Finset (ZMod N)) :
    (oppositePairs x s).card ≤
      (hits (fun p => {-p.1}) (fun p => {p.1,p.2}) (pairs x) s).card + 12 := by
  let F := fun y => (link x).filter (fun p => p.1=y)
  let S := fun y => (link x).filter (fun p => p.2=y)
  have hw : ∀ T : ZMod N → Finset (ZMod N × ZMod N), (∀ y, (T y).card ≤ 3) →
      ((fixed N).biUnion T).card ≤ 6 := by
    intro T ht
    apply card_biUnion_le.trans
    apply (sum_le_sum (s := fixed N) (fun y _ => ht y)).trans
    simp only [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right 3 (fixed_card N)
  have he := (card_union_le _ _).trans
    (Nat.add_le_add (hw F (link_fiber x)) (hw S (link_snd x)))
  apply le_trans _ (Nat.add_le_add_left he _)
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro p hp
  obtain ⟨hi,hn⟩ := mem_filter.mp hp
  obtain ⟨hl,hy,hz⟩ := mem_filter.mp hi
  by_cases h : p.1 = -p.1
  · exact mem_union_right _ (mem_union_left _ (mem_biUnion.mpr ⟨p.1,
      mem_filter.mpr ⟨mem_univ _,h⟩,mem_filter.mpr ⟨hl,rfl⟩⟩))
  by_cases h' : p.2 = -p.2
  · exact mem_union_right _ (mem_union_right _ (mem_biUnion.mpr ⟨p.2,
      mem_filter.mpr ⟨mem_univ _,h'⟩,mem_filter.mpr ⟨hl,rfl⟩⟩))
  have h1 := Ne.symm (mem_filter.mp hl).2.1
  have h2 : p.2 ≠ -p.1 := by intro h2;exact (mem_available.mp hz).1 (by rw [h2];exact hn)
  exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hl,h,h',h1,h2⟩,
    singleton_subset_iff.mpr hn,insert_subset hy (singleton_subset_iff.mpr hz)⟩)

theorem K_size (x : ZMod N) : (pairs x).card ≤ N*3 := by
  have hs : pairs x ⊆ univ.biUnion (fun y => (link x).filter (fun p => p.1=y)) := by
    intro p hp
    exact mem_biUnion.mpr ⟨p.1,mem_univ _,mem_filter.mpr ⟨(mem_filter.mp hp).1,rfl⟩⟩
  apply (card_le_card hs).trans
  apply card_biUnion_le.trans
  simpa [ZMod.card] using (sum_le_sum (s := univ) (fun y _ => link_fiber x y))
end Witness

end Auxiliary
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Witness

def affine (v : ZMod N) (r : Bool) (y : ZMod N) :=
  if r then -(y+y+v) else y+y+v

def good (v : ZMod N) (r : Bool) :=
  univ.filter (fun y => affine v r y ≠ -affine v r y ∧ y ≠ -y ∧
    y ≠ affine v r y ∧ y ≠ -affine v r y)

theorem affine_fiber (v : ZMod N) (r : Bool) (z : ZMod N) :
    (univ.filter (fun y => affine v r y = z)).card ≤ 2 := by
  apply le_trans _ (congruence_count 2 (by decide) ((if r then -z else z)-v))
  apply card_le_card
  intro y hy
  have he := (mem_filter.mp hy).2
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  rw [← he]
  cases r <;> simp [affine,two_mul]

theorem W_regular (v : ZMod N) (r : Bool) :
    Regular (fun y => {affine v r y}) (fun y => {y}) (good v r) 1 6 := by
  constructor
  · intro i _
    exact (card_union_le _ _).trans (by simp)
  · intro i _
    exact ⟨i,mem_union_right _ (mem_singleton_self _)⟩
  · intro i _
    simp
  · intro i hi
    obtain ⟨_,h,h',h1,h2⟩ := mem_filter.mp hi
    unfold labels
    rw [coeff_union,single h,single h']
    · norm_num
    intro x hx y hy
    rw [mem_singleton.mp hx,mem_singleton.mp hy]
    exact ⟨Ne.symm h1,Ne.symm h2⟩
  intro z
  apply le_trans (b := (insert z (univ.filter fun y => affine v r y = z)).card)
  · apply card_le_card
    intro i hi
    have he := (mem_filter.mp hi).2
    simp only [labels,mem_union,mem_singleton] at he
    rcases he with h|h
    · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,h.symm⟩)
    exact mem_insert.mpr (Or.inl h.symm)
  exact (card_insert_le _ _).trans ((Nat.add_le_add_right (affine_fiber v r z) 1).trans (by decide))

def found (v : ZMod N) (r : Bool) (s : Finset (ZMod N)) :=
  (available s).filter (fun y => affine v r y ∈ s)

theorem W_count (v : ZMod N) (r : Bool) (s : Finset (ZMod N)) :
    (found v r s).card ≤
      (hits (fun y => {affine v r y}) (fun y => {y}) (good v r) s).card + 10 := by
  let D := (fixed N).biUnion (fun z => univ.filter (fun y => affine v r y = z))
  let C := univ.filter (fun y => (3:ZMod N)*y = -v)
  have hd : D.card ≤ 4 := by
    apply card_biUnion_le.trans
    apply (sum_le_sum (s := fixed N) (fun z _ => affine_fiber v r z)).trans
    simp only [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right 2 (fixed_card N)
  have hc : C.card ≤ 3 := by simpa [C] using congruence_count 3 (by decide) (-v)
  have hu : (D ∪ (fixed N ∪ insert (-v) C)).card ≤ 10 := (card_union_le _ _).trans
    (Nat.add_le_add hd ((card_union_le _ _).trans (Nat.add_le_add (fixed_card N)
      ((card_insert_le _ _).trans (Nat.add_le_add_right hc 1)))))
  apply le_trans _ (Nat.add_le_add_left hu _)
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro y hy
  obtain ⟨ha,hb⟩ := mem_filter.mp hy
  by_cases he : affine v r y = -affine v r y
  · exact mem_union_right _ (mem_union_left _ (mem_biUnion.mpr ⟨affine v r y,
      mem_filter.mpr ⟨mem_univ _,he⟩,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩))
  by_cases h : y = -y
  · exact mem_union_right _ (mem_union_right _ (mem_union_left _
      (mem_filter.mpr ⟨mem_univ _,h⟩)))
  have hn : y ≠ affine v r y := fun eq => (mem_available.mp ha).1 (by rw [eq];exact hb)
  by_cases hh : y = -affine v r y
  · apply mem_union_right
    apply mem_union_right
    apply mem_union_right
    cases r
    · apply mem_insert_of_mem
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      simp only [affine,Bool.false_eq_true,ite_false] at hh
      calc
        (3:ZMod N)*y = (y+y)+y := by ring
        _ = (y+y)+ -(y+y+v) := congrArg (fun z => y+y+z) hh
        _ = -v := by abel
    simp only [affine,ite_true,neg_neg] at hh
    apply mem_insert.mpr
    left
    have : (y+y+v) - y = 0 := sub_eq_zero.mpr hh.symm
    exact sub_eq_zero.mp (by rw [← this];abel)
  exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,he,h,hn,hh⟩,
    singleton_subset_iff.mpr hb,singleton_subset_iff.mpr ha⟩)
end Witness

end Auxiliary
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Witness
structure Counts (G : ℕ → Finset (ZMod N) → Prop) (j : ℕ) where
  τ : ℕ → ℝ
  err : ℕ → ℝ
  δ : ℝ
  Δ : ℝ
  k : ℕ
  h : ℕ
  Y : ℕ
  W : ℕ
  V : ℕ
  K : ℕ
  guard : OrbitGuard G τ err (log N) δ Δ k j
  cap : 6*h ≤ k
  orderY : h ≤ Y
  orderW : h ≤ W
  orderV : h ≤ V
  orderK : h ≤ K

namespace Counts
variable (T : Counts G j)

def price (m d : ℕ) (c : ℝ) :=
  ((N*3:ℕ):ℝ)^T.h * joint j T.h d c (T.τ j) (-log N+T.δ+3*T.k*T.Δ)
    (∑ i ∈ range j, T.err i) / ((m+1-T.h : ℕ):ℝ)^T.h

theorem before_guard : OrbitGuard (before G j) T.τ T.err (log N) T.δ T.Δ T.k j :=
  ⟨T.guard.initial,T.guard.mono,fun i hi s hs => T.guard.positive i hi s (hs hi),
    T.guard.increments,T.guard.error,fun i hi s hs => T.guard.size i hi s (hs hi),
    fun i hi s hs => T.guard.danger i hi s (hs hi)⟩

def event (G : ℕ → Finset (ZMod N) → Prop) (j : ℕ) (F : Finset (ZMod N) → Prop) :=
  fun w => activeUntil G 0 j w ∧ F (w j)

theorem tail {ι : Type} [DecidableEq ι] {X Y : ι → Finset (ZMod N)} {U : Finset ι}
    {d m e : ℕ} {c : ℝ} (hj : j ≤ n) (hm : T.h ≤ m)
    (H : Regular X Y U d c) (hu : U.card ≤ N*3) (f : Finset (ZMod N) → ℕ)
    (hf : ∀ s, f s ≤ (hits X Y U s).card + e) :
    prob n (event G j fun s => ¬ f s ≤ 54*m+e) ≤ T.price m d c := by
  unfold event
  rw [observed G (fun s => ¬ f s ≤ 54*m+e) hj]
  have ht := H.tail T.before_guard T.cap m
  have hp : 0 < m+1-T.h := by omega
  unfold price
  rw [le_div_iff₀ (by positivity),mul_comm]
  apply le_trans _ (ht.trans ?_)
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply restricted_mono
    intro s
    have := hf s
    unfold indicator
    split_ifs <;> norm_num
    omega
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (Nat.cast_le.mpr hu) _) (by unfold joint;positivity)

theorem small {S : Finset (ZMod N)} : S.card ≤ N*3 := by
  have h : S.card ≤ N := by simpa [ZMod.card] using card_le_univ S
  omega

theorem exceptional (hj : j ≤ n) :
    prob n (event G j fun s => ¬ (available s \ ordinarySet s).card ≤ 54*T.Y+2) ≤
      T.price T.Y 1 4 :=
  T.tail hj T.orderY (Y_regular N) small _ Y_count

theorem translated (hj : j ≤ n) (x : ZMod N) :
    prob n (event G j fun s => ¬ (plusRow s x ∩ minusRow s x).card ≤ 54*T.V+4) ≤
      T.price T.V 2 7 :=
  T.tail hj T.orderV (V_regular x) small _ (V_count x)

theorem linked (hj : j ≤ n) (x : ZMod N) :
    prob n (event G j fun s => ¬ (oppositePairs x s).card ≤ 54*T.K+12) ≤
      T.price T.K 1 7 :=
  T.tail hj T.orderK (K_regular x) (K_size x) _ (K_count x)

theorem doubled (hj : j ≤ n) (x : ZMod N) (r : Bool) :
    prob n (event G j fun s => ¬ (found x r s).card ≤ 54*T.W+10) ≤
      T.price T.W 1 6 :=
  T.tail hj T.orderW (W_regular x r) small _ (W_count x r)

end Counts
end Witness

end Auxiliary
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Witness
namespace Counts
variable (T : Counts G j)

def roots (x : ZMod N) (s : Finset (ZMod N)) :=
  (plusRow s x ∩ minusRow s x).card ≤ 54*T.V+4 ∧
  (oppositePairs x s).card ≤ 54*T.K+12 ∧
  (found x true s).card ≤ 54*T.W+10 ∧
  (found x false s).card ≤ 54*T.W+10

def bounds (s : Finset (ZMod N)) :=
  (available s \ ordinarySet s).card ≤ 54*T.Y+2 ∧ ∀ x, T.roots x s

def total :=
  T.price T.Y 1 4 + N*(T.price T.V 2 7 + (T.price T.K 1 7 +
    (T.price T.W 1 6 + T.price T.W 1 6)))

theorem combine {F H : Finset (ZMod N) → Prop} {p q : ℝ}
    (hf : prob n (event G j fun s => ¬ F s) ≤ p)
    (hh : prob n (event G j fun s => ¬ H s) ≤ q) :
    prob n (event G j fun s => ¬(F s ∧ H s)) ≤ p+q := by
  apply le_trans _ (add_le_add hf hh)
  apply prob_union
  intro w _ _
  unfold event
  tauto

theorem all_roots (hj : j ≤ n) :
    prob n (event G j fun s => ¬ T.bounds s) ≤ T.total := by
  apply combine (T.exceptional hj)
  apply le_trans (prob_sum univ (fun x => event G j (fun s => ¬ T.roots x s)) _ ?_)
  · have ht := sum_le_sum (s := univ) (fun x _ =>
      combine (T.translated hj x) (combine (T.linked hj x)
        (combine (T.doubled hj x true) (T.doubled hj x false))))
    simpa only [sum_const,nsmul_eq_mul,card_univ,ZMod.card,roots] using ht
  rintro w ⟨ha,hf⟩
  obtain ⟨x,hx⟩ := not_forall.mp hf
  exact ⟨x,mem_univ _,ha,hx⟩

theorem doubled_mask {s : Finset (ZMod N)} (hs : T.bounds s) (x : ZMod N) :
    (witnessMask x s).card ≤ 3*(54*T.W+10) := by
  have ht : witnessMask x s ⊆ found x false s ∪ (found (-x) false s ∪ found (-x) true s) := by
    intro y hy
    obtain ⟨ha,hb⟩ := mem_filter.mp hy
    rcases hb with h|h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨ha,h⟩)
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨ha,by simpa [affine,sub_eq_add_neg] using h⟩))
    exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨ha,by
      simp only [affine,ite_true]
      rw [show -(y+y+ -x) = x-(y+y) by abel]
      exact h⟩))
  apply (card_le_card ht).trans
  have he := (card_union_le _ _).trans (Nat.add_le_add (hs.2 x).2.2.2
    ((card_union_le _ _).trans (Nat.add_le_add (hs.2 (-x)).2.2.2 (hs.2 (-x)).2.2.1)))
  exact he.trans (by omega)

end Counts

def auxiliary (B : ℕ) (T : ∀ i, i ≤ n → Counts G i) (i : ℕ) (s : Finset (ZMod N)) :=
  RepCap s B ∧ ∀ hi : i ≤ n, (T i hi).bounds s

def price (B : ℕ) (T : ∀ i, i ≤ n → Counts G i) :=
  ∑ i ∈ range (n+1), (repPrice N n B + if hi : i ≤ n then (T i hi).total else 0)

theorem auxiliary_failure (B : ℕ) (T : ∀ i, i ≤ n → Counts G i)
    (hg : ∀ i < n, ∀ s, G i s → available s ≠ ∅ ∧ tight i s 1) :
    prob n (failedAt G (auxiliary B T) n) ≤ price B T := by
  apply first_failure
  intro i hi
  simp only [hi,dite_true]
  rw [← observed G _ hi]
  have hr := rep_at B hi hg
  rw [← observed G _ hi] at hr
  simpa only [auxiliary,hi,forall_true_left,Counts.event] using!
    (Counts.combine (F := fun s => RepCap s B) hr ((T i hi).all_roots hi))

end Witness

end Auxiliary
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Witness

def reached (i : ℕ) (s : Finset (ZMod N)) := Legal s ∧ s.card = i

theorem supported (hg : ∀ i < n, ∀ s, G i s → available s ≠ ∅)
    (hj : j ≤ n) (m i : ℕ) (hm : i+m=j) (s : Finset (ZMod N)) (hs : reached i s) :
    restricted (before G j) (indicator fun t => ¬reached j t) m i s = 0 := by
  induction m generalizing s i with
  | zero =>
    have hi : i = j := by omega
    subst i
    simp [restricted,indicator,hs]
  | succ m ih =>
    rw [restricted]
    split
    next ht =>
      have he := hg i (by omega) s (ht (by omega))
      have hh : ∀ x ∈ available s,
          restricted (before G j) (indicator fun t => ¬reached j t) m (i+1) (insert x s) = 0 := by
        intro x hx
        have h := mem_available.mp hx
        exact ih (i+1) (by omega) _ ⟨h.2,by rw [card_insert_of_notMem h.1,hs.2]⟩
      simp [step,he,sum_eq_zero hh]
    rfl

def conditions (B : ℕ) (T : ∀ i, i ≤ n → Counts G i) (i : ℕ) (s : Finset (ZMod N)) :=
  reached i s ∧ auxiliary B T i s

theorem first (B : ℕ) (T : ∀ i, i ≤ n → Counts G i)
    (hg : ∀ i < n, ∀ s, G i s → available s ≠ ∅ ∧ tight i s 1) :
    prob n (failedAt G (conditions B T) n) ≤ price B T := by
  have hz : prob n (failedAt G reached n) ≤ 0 := by
    have h := first_failure G reached n (fun _ => 0) (fun i hi =>
      (supported (fun l hl s hs => (hg l hl s hs).1) hi i 0 (by omega) ∅
        (by simp [reached,Legal])).le)
    simpa using h
  apply le_trans _ ((add_le_add hz (auxiliary_failure B T hg)).trans (by rw [zero_add]))
  apply prob_union
  rintro w _ _ ⟨i,hi,ha,h⟩
  by_cases he : reached i (w i)
  · exact Or.inr ⟨i,hi,ha,fun hx => h ⟨he,hx⟩⟩
  exact Or.inl ⟨i,hi,ha,he⟩

end Witness

end Auxiliary
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Witness
variable {T : Control G n V J} (L : LogControl T)
    (B : ℕ) (W : ∀ i, i ≤ n → Counts G i)

include L in
theorem initial (hb : 0 < b)
    (hi : tight 0 (∅ : Finset (ZMod N)) I)
    (hg : ∀ i < n, ∀ s, G i s → available s ≠ ∅ ∧ tight i s 1)
    (close : ∀ i ≤ n, ∀ s, conditions B W i s →
      tight i s (extend N 0 n I (T.allowance b)) → G i s) :
    Chain N G n (price B W + penalty N V J b) :=
  (Chain.initial _ L hb hi close).loosen (add_le_add (first B W hg) le_rfl)

include L in
theorem restart {p : ℝ} (previous : Chain N P (o+j) p) (R : Refinement P o j I a p)
    (hb : 0 < b) (hi : ∀ s, P o s → tight o s I)
    (hj : o+j ≤ n) (hold : ∀ i < o+j, ∀ s, P i s → G i s) (hn : 0 ≤ a)
    (hg : ∀ i < n, ∀ s, G i s → available s ≠ ∅ ∧ tight i s 1)
    (close : ∀ i, o+j ≤ i → i ≤ n → ∀ s, conditions B W i s →
      tight i s (extend N (o+j) (n-(o+j)) (update N o j I (T.allowance b) a) (T.allowance b)) →
        G i s) :
    Chain N G n (p + R.price + (price B W + penalty N V J b)) :=
  (Chain.grow previous R _ L hb hi hj hold hn close).loosen
    (add_le_add le_rfl (add_le_add (first B W hg) le_rfl))

end Witness

end Auxiliary
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

def time (N i : ℕ) := (i:ℝ)^2/(2*N)
def increment (N i : ℕ) := time N (i+1) - time N i
def lag (N : ℕ) (a : ℝ) := a/√(N:ℝ)+3/(2*N)

theorem time_mono (N : ℕ) : Monotone (time N) := by
  intro i j h
  unfold time
  gcongr

theorem incr_exact (N i : ℕ) :
    increment N i = (i:ℝ)/N+1/(2*N) := by
  unfold increment time
  push_cast
  ring

theorem incr_upper (h : j < n) : increment N j ≤ (n:ℝ)/N := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  have he : ((j:ℝ)+1) ≤ n := by exact_mod_cast h
  rw [incr_exact]
  apply le_trans _ (div_le_div_of_nonneg_right he (by positivity))
  rw [add_div]
  apply add_le_add le_rfl
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith [(Nat.cast_nonneg (α:=ℝ) N)])

variable {s : Finset (ZMod N)}

theorem tight.size (h : tight j s a) : legalSize j s ∨ 1 < a := by
  by_cases he : 1 < a
  · exact Or.inr he
  left
  intro R hr
  have hi := (row_below R hr j).trans (h.1.trans (le_of_not_gt he))
  exact ⟨(le_add_of_nonneg_right (abs_nonneg _)).trans hi,
    (le_add_of_nonneg_left (abs_nonneg _)).trans hi⟩

theorem tight.log_bound (h : tight j s a) :
    log N - 3*time N j - a ≤ log ((available s).card:ℝ) := by
  have hh := (abs_le.mp h.2).1
  unfold logRow at hh
  unfold time
  rw [mul_div_assoc] at hh
  linarith

theorem tight.lower (h : tight j s a) (hq : available s ≠ ∅)
    (R : Row N) (hr : R.active s) :
    3*((available s).card*increment N j) - (available s).card*lag N a ≤ R.weight*R.D s := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  have hq' : 0 < ((available s).card:ℝ) := by exact_mod_cast card_pos.mpr (ne_empty_iff_nonempty.mp hq)
  have hu := (abs_le.mp ((le_add_of_nonneg_right (abs_nonneg _)).trans
    ((row_below R hr j).trans h.1))).1
  unfold Row.u ratio at hu
  rw [pow_one] at hu
  have ht := mul_le_mul_of_nonneg_right hu
    (by positivity : 0 ≤ ((available s).card:ℝ)/√(N:ℝ))
  rw [incr_exact]
  unfold lag
  field_simp at ht ⊢
  rw [Real.sq_sqrt hn.le] at ht
  have hf := mul_le_mul_of_nonneg_right ht (Real.sqrt_nonneg N)
  rw [neg_mul,mul_assoc (a*_),(Real.mul_self_sqrt hn.le)] at hf
  linarith

end Auxiliary
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

def minimum (N n : ℕ) (a : ℝ) := exp (log N - 3*time N n - a)

def overlapCost (k B : ℕ) (V : ℝ) :=
  k*(V+4*((B:ℝ)+2))+(k:ℝ)^2*(16*((B:ℝ)+2)+8)/2

def orbitError (N n k B : ℕ) (a V : ℝ) :=
  2*k*lag N a + overlapCost k B V / minimum N n a

variable {s : Finset (ZMod N)} {B : ℕ}

theorem tight.arithmetic (h : tight j s a) (hq : available s ≠ ∅)
    (hv : 0 ≤ V) (hV : ∀ x ∈ available s, ((plusRow s x ∩ minusRow s x).card:ℝ) ≤ V) :
    ArithmeticRows s ((available s).card*increment N j) ((available s).card*lag N a) V := by
  have ha := (error_nonneg _ _).trans h.1
  apply arithmetic_of_links _ _ _ _ (by unfold lag;positivity) hv hV
  · intro x hx he
    exact h.lower hq ⟨.involution,x,available_ne_zero hx,by simp [← he]⟩
      ⟨(mem_available.mp hx).1,Or.inr (by rw [← he];exact (mem_available.mp hx).1)⟩
  · intro x hx he
    exact h.lower hq ⟨.reflection,x,available_ne_zero hx,by simp [he]⟩
      ⟨(mem_available.mp hx).1,Or.inl rfl⟩
  intro x hx he hn
  exact h.lower hq ⟨.difference,x,available_ne_zero hx,by simp [he]⟩
    ⟨(mem_available.mp hx).1,Or.inr hn⟩

theorem tight.minimum_le (h : tight j s a) (hq : available s ≠ ∅) (hj : j ≤ n) :
    minimum N n a ≤ (available s).card := by
  have hp : 0 < ((available s).card:ℝ) := by exact_mod_cast card_pos.mpr (ne_empty_iff_nonempty.mp hq)
  rw [← exp_log hp]
  apply exp_le_exp.mpr
  exact le_trans (by linarith [time_mono N hj]) h.log_bound

structure Status (G : ℕ → Finset (ZMod N) → Prop) (n B : ℕ) (a V : ℝ) : Prop where
  nonneg : 0 ≤ a
  overlap : 0 ≤ V
  rows : ∀ i < n, ∀ s, G i s → available s ≠ ∅ ∧ tight i s a ∧ RepCap s B ∧
    ∀ x ∈ available s, ((plusRow s x ∩ minusRow s x).card:ℝ) ≤ V

theorem Status.guard (H : Status G n B a V) (hj : j ≤ n) (k : ℕ) :
    OrbitGuard G (time N) (fun _ => orbitError N n k B a V) (log N) a ((n:ℝ)/N) k j := by
  have hv := H.overlap
  have ha := H.nonneg
  refine orbitGuard_of_rows G _ _ _ _ _ _ _ (by simp [time]) (time_mono N)
    (fun i hi => incr_upper (hi.trans_le hj)) ?_ ?_
  · intro i _
    unfold orbitError overlapCost lag minimum
    positivity
  intro i hi s hs
  obtain ⟨hq,ht,hb,hr⟩ := H.rows i (hi.trans_le hj) s hs
  refine ⟨hq,ht.log_bound,B,_,V,hb,ht.arithmetic hq hv hr,?_⟩
  have hmin := ht.minimum_le hq (hi.le.trans hj)
  have he := mul_le_mul_of_nonneg_right hmin
    (by unfold overlapCost minimum;positivity : 0 ≤ overlapCost k B V/minimum N n a)
  rw [mul_div_cancel₀ _ (by unfold minimum;positivity)] at he
  unfold orbitError
  unfold overlapCost at he ⊢
  linarith only [he]

end Auxiliary
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Witness.Counts
variable (T : Counts G j)

def ν := -log N + T.δ + 3*T.k*T.Δ

def ratio (m d : ℕ) (c : ℝ) :=
  ((N*3:ℕ):ℝ) * (j:ℝ)^d * exp (d*T.ν + (3*d-c)*T.τ j) *
    (1+(j:ℝ)*exp (T.ν+2*T.τ j))^3 / (m+1-T.h:ℕ)

theorem price_eq (m d : ℕ) (c : ℝ) :
    T.price m d c = exp (∑ i ∈ range j, T.err i) * T.ratio m d c ^ T.h := by
  unfold price joint ratio ν
  rw [div_pow,← mul_div_assoc]
  simp only [mul_pow,← exp_natCast_mul,← pow_mul]
  rw [Nat.mul_comm d T.h,Nat.mul_comm 3 T.h]
  push_cast
  rw [show (∑ i ∈ range j, T.err i) +
      (T.h:ℝ)*d*(-log N+T.δ+3*T.k*T.Δ)+(3*((T.h:ℝ)*d)-T.h*c)*T.τ j =
      (∑ i ∈ range j, T.err i) + (T.h:ℝ)*(d*(-log N+T.δ+3*T.k*T.Δ)+(3*d-c)*T.τ j)
      by ring,exp_add]
  ring

theorem decay {m d : ℕ} {c R : ℝ}
    (he : (∑ i ∈ range j, T.err i) ≤ T.h*R/10000)
    (hr : T.ratio m d c ≤ exp (-R/2000))
    (hh : 100000*log N ≤ T.h*R) :
    T.price m d c ≤ exp (-40*log N) := by
  rw [T.price_eq]
  apply le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by unfold ratio;positivity) hr T.h) (exp_pos _).le)
  rw [← exp_natCast_mul,← exp_add]
  apply exp_le_exp.mpr
  linarith

structure Decay (R : ℝ) : Prop where
  errors : (∑ i ∈ range j, T.err i) ≤ T.h*R/10000
  order : 100000*log N ≤ T.h*R
  y : T.ratio T.Y 1 4 ≤ exp (-R/2000)
  w : T.ratio T.W 1 6 ≤ exp (-R/2000)
  v : T.ratio T.V 2 7 ≤ exp (-R/2000)
  k : T.ratio T.K 1 7 ≤ exp (-R/2000)

theorem total_bound {R : ℝ} (H : T.Decay R) : T.total ≤ (1+4*N)*exp (-40*log N) := by
  have hy := T.decay H.errors H.y H.order
  have hw := T.decay H.errors H.w H.order
  have hv := T.decay H.errors H.v H.order
  have hk := T.decay H.errors H.k H.order
  apply (add_le_add hy (mul_le_mul_of_nonneg_left
    (add_le_add hv (add_le_add hk (add_le_add hw hw))) (Nat.cast_nonneg N))).trans
  exact le_of_eq (by ring)

end Witness.Counts

end Auxiliary
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Witness
variable {R : ℝ} {B : ℕ} {T : ∀ i, i ≤ n → Counts G i}

theorem price_bound (hN : 14 ≤ N) (hn : n ≤ N)
    (hb : exp 2*(n*Row.r N n)+40*log N ≤ B) (ht : ∀ i hi, (T i hi).Decay R) :
    price B T ≤ exp (-37*log N) := by
  have hn' : 14 ≤ (N:ℝ) := by exact_mod_cast hN
  have hp : 0 < (N:ℝ) := by linarith
  have hr : repPrice N n B ≤ 2*N*exp (-40*log N) := by
    unfold repPrice
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact exp_le_exp.mpr (by linarith)
  have hm : ∀ i ∈ range (n+1), (repPrice N n B +
      if hi : i ≤ n then (T i hi).total else 0) ≤ (1+6*N)*exp (-40*log N) := by
    intro i hi
    have h := Nat.le_of_lt_succ (mem_range.mp hi)
    simp only [h,dite_true]
    exact (add_le_add hr ((T i h).total_bound (ht i h))).trans (le_of_eq (by ring))
  apply (sum_le_sum hm).trans
  rw [sum_const,nsmul_eq_mul,card_range,← mul_assoc]
  have hh : ((n+1:ℕ):ℝ)*(1+6*N) ≤ (N:ℝ)^3 := by
    apply le_trans (b := (2*(N:ℝ))*(7*N))
    · apply mul_le_mul _ _ (by positivity) (by positivity)
      · push_cast
        linarith [(Nat.cast_le.mpr hn : (n:ℝ) ≤ N)]
      linarith
    nlinarith [mul_le_mul_of_nonneg_right hn' (sq_nonneg (N:ℝ))]
  apply (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ exp (-40*log N))).trans
  rw [show (N:ℝ)^3 = exp (3*log N) by simpa only [exp_log hp,Nat.cast_ofNat] using (exp_natCast_mul 3 (log N)).symm,← exp_add]
  exact le_of_eq (by ring_nf)

theorem first_bound (hN : 14 ≤ N) (hn : n ≤ N)
    (hb : exp 2*(n*Row.r N n)+40*log N ≤ B) (ht : ∀ i hi, (T i hi).Decay R)
    (hg : ∀ i < n, ∀ s, G i s → available s ≠ ∅ ∧ tight i s 1) :
    prob n (failedAt G (conditions B T) n) ≤ exp (-37*log N) :=
  (first _ _ hg).trans (price_bound hN hn hb ht)

end Witness

end Auxiliary
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Witness
def scale (N j d : ℕ) (c τ : ℝ) :=
  (N:ℝ) * (j:ℝ)^d * exp (-(d:ℝ)*log N + (3*d-c)*τ)

namespace Counts
variable (T : Counts G j) {R : ℝ}

theorem ratio_le {d m : ℕ} {c : ℝ} (hR : 100000 ≤ R)
    (hd : d ≤ 2) (hm : T.h ≤ m) (hν : T.δ + 3*T.k*T.Δ ≤ 2)
    (hx : (j:ℝ)*exp (T.ν+2*T.τ j) ≤ 1)
    (hs : exp (R/1500)*scale N j d c (T.τ j) ≤ ((m+1-T.h:ℕ):ℝ)) :
    T.ratio m d c ≤ exp (-R/2000) := by
  have hc : 0 < m+1-T.h := by omega
  have hd' : (d:ℝ) ≤ 2 := by exact_mod_cast hd
  have ht : (d:ℝ)*(T.δ+3*T.k*T.Δ) ≤ 4 :=
    (mul_le_mul_of_nonneg_left hν (Nat.cast_nonneg d)).trans (by linarith)
  have hu : exp (d*T.ν+(3*d-c)*T.τ j) ≤
      exp (-(d:ℝ)*log N + (3*d-c)*T.τ j) * exp 4 := by
    rw [← exp_add]
    apply exp_le_exp.mpr
    unfold ν
    linarith
  have hv : (1+(j:ℝ)*exp (T.ν+2*T.τ j))^3 ≤ 8 := by
    apply (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl hx) 3).trans
    norm_num
  have ha : 24*exp 4 ≤ exp (-R/2000)*exp (R/1500) := by
    have h : 2 ≤ exp 1 := by linarith [add_one_le_exp (1:ℝ)]
    have h5 := pow_le_pow_left₀ (by norm_num) h 5
    rw [← exp_natCast_mul] at h5
    norm_num at h5
    rw [← exp_add]
    apply le_trans (b := exp 5*exp 4)
    · exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    rw [← exp_add]
    exact exp_le_exp.mpr (by linarith)
  unfold ratio
  rw [div_le_iff₀ (by positivity)]
  apply (mul_le_mul (mul_le_mul_of_nonneg_left hu (by positivity)) hv (by positivity)
    (by positivity)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hs (by positivity))
  rw [← mul_assoc (exp (-R/2000))]
  apply le_trans _ (mul_le_mul_of_nonneg_right ha (by unfold scale;positivity :
    0 ≤ scale N j d c (T.τ j)))
  unfold scale
  push_cast
  exact le_of_eq (by ring)

end Counts
end Witness

end Auxiliary
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Witness
variable {h d : ℕ} {c R : ℝ}

def target (N j h d : ℕ) (c R : ℝ) :=
  h + ⌈exp (R/1500)*scale N j d c (time N j)⌉₊

omit [NeZero N] in
theorem target_order : h ≤ target N j h d c R := Nat.le_add_right _ _

omit [NeZero N] in
theorem target_lower :
    exp (R/1500)*scale N j d c (time N j) ≤ ((target N j h d c R + 1 - h:ℕ):ℝ) := by
  apply (Nat.le_ceil _).trans
  apply Nat.cast_le.mpr
  unfold target
  omega

omit [NeZero N] in
theorem target_upper :
    (target N j h d c R:ℝ) ≤ (h:ℝ)+exp (R/1500)*scale N j d c (time N j)+1 := by
  unfold target
  push_cast
  rw [add_assoc]
  exact add_le_add le_rfl (Nat.ceil_lt_add_one (by unfold scale;positivity)).le

theorem scale_one (j : ℕ) (c τ : ℝ) :
    scale N j 1 c τ = (j:ℝ)*exp ((3-c)*τ) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  unfold scale
  rw [exp_add,neg_mul,exp_neg]
  norm_num [exp_log hn]
  field_simp

theorem scale_pair (j : ℕ) :
    scale N j 2 7 (time N j) = 2*time N j*exp (-time N j) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  unfold scale
  rw [exp_add,neg_mul,exp_neg,exp_natCast_mul,exp_log hn]
  norm_num
  unfold time
  field_simp

theorem scale_pair_le (j : ℕ) : scale N j 2 7 (time N j) ≤ 2 := by
  rw [scale_pair,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  linarith [add_one_le_exp (time N j)]

def overlap (h : ℕ) (R : ℝ) := 54*((h:ℝ)+2*exp (R/1500)+1)+4

theorem overlap_bound (j : ℕ) :
    ((54*target N j h 2 7 R + 4:ℕ):ℝ) ≤ overlap h R := by
  unfold overlap
  push_cast
  apply add_le_add _ le_rfl
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply target_upper.trans
  rw [mul_comm 2]
  exact add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (scale_pair_le j) (exp_pos _).le)) le_rfl

end Witness

end Auxiliary
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Witness
variable {h B : ℕ} {R : ℝ}

def caps (B h : ℕ) (R : ℝ) (j : ℕ) (s : Finset (ZMod N)) :=
  reached j s ∧ RepCap s B ∧
    (available s \ ordinarySet s).card ≤ 54*target N j h 1 4 R+2 ∧
    ∀ x, (plusRow s x ∩ minusRow s x).card ≤ 54*target N j h 2 7 R+4 ∧
      (oppositePairs x s).card ≤ 54*target N j h 1 7 R+12 ∧
      (found x true s).card ≤ 54*target N j h 1 6 R+10 ∧
      (found x false s).card ≤ 54*target N j h 1 6 R+10

theorem status (ha : 0 ≤ a)
    (hg : ∀ i < n, ∀ s, G i s → available s ≠ ∅ ∧ tight i s a ∧ caps B h R i s) :
    Status G n B a (overlap h R) := by
  refine ⟨ha,by unfold overlap;positivity,?_⟩
  intro i hi s hs
  obtain ⟨hq,ht,_,hb,_,hr⟩ := hg i hi s hs
  exact ⟨hq,ht,hb,fun x _ => (Nat.cast_le.mpr (hr x).1).trans (overlap_bound i)⟩

def schedule (H : Status G n B a (overlap h R)) (j : ℕ) (hj : j ≤ n) : Counts G j where
  τ := time N
  err := fun _ => orbitError N n (6*h) B a (overlap h R)
  δ := a
  Δ := (n:ℝ)/N
  k := 6*h
  h := h
  Y := target N j h 1 4 R
  W := target N j h 1 6 R
  V := target N j h 2 7 R
  K := target N j h 1 7 R
  guard := H.guard hj _
  cap := le_rfl
  orderY := target_order
  orderW := target_order
  orderV := target_order
  orderK := target_order

structure Scales (N n B h : ℕ) (a R : ℝ) : Prop where
  large : 14 ≤ N
  horizon : n ≤ N
  loose : 0 ≤ a
  small : a ≤ 1
  growth : 100000 ≤ R
  rep : exp 2*(n*Row.r N n)+40*log N ≤ B
  order : 100000*log N ≤ h*R
  jump : a + 3*((6*h:ℕ):ℝ)*((n:ℝ)/N) ≤ 2
  rare : (n:ℝ)*exp (-log N+2+2*time N n) ≤ 1
  errors : (n:ℝ)*orbitError N n (6*h) B a (overlap h R) ≤ h*R/10000

theorem Scales.decay (S : Scales N n B h a R)
    (H : Status G n B a (overlap h R)) (j : ℕ) (hj : j ≤ n) :
    (schedule H j hj).Decay R := by
  let T := schedule H j hj
  have hν : T.δ+3*T.k*T.Δ ≤ 2 := S.jump
  have hr : (j:ℝ)*exp (T.ν+2*T.τ j) ≤ 1 := by
    apply le_trans _ S.rare
    apply mul_le_mul (Nat.cast_le.mpr hj) _ (by positivity) (by positivity)
    apply exp_le_exp.mpr
    have hm : T.τ j ≤ time N n := time_mono N hj
    unfold Counts.ν
    linarith
  refine ⟨?_,S.order,T.ratio_le S.growth (by decide) T.orderY hν hr target_lower,
    T.ratio_le S.growth (by decide) T.orderW hν hr target_lower,
    T.ratio_le S.growth (by decide) T.orderV hν hr target_lower,
    T.ratio_le S.growth (by decide) T.orderK hν hr target_lower⟩
  simp only [schedule,sum_const,card_range,nsmul_eq_mul]
  have ha := S.loose
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj)
    (by unfold orbitError lag minimum overlapCost overlap;positivity)).trans S.errors

end Witness

end Auxiliary
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Witness
variable {h B : ℕ} {R : ℝ}

theorem Scales.failure (S : Scales N n B h a R)
    (hg : ∀ i < n, ∀ s, G i s → available s ≠ ∅ ∧ tight i s a ∧ caps B h R i s) :
    prob n (failedAt G (caps B h R) n) ≤ exp (-37*log N) := by
  let H := status S.loose hg
  have ht := first_bound S.large S.horizon S.rep (S.decay H) (fun i hi s hs => by
    obtain ⟨hq,he,_⟩ := hg i hi s hs
    exact ⟨hq,he.1.trans S.small,he.2.trans S.small⟩)
  apply le_trans _ ht
  apply expect_supported
  intro w _ _
  have hh : failedAt G (caps B h R) n w → failedAt G (conditions B (schedule H)) n w := by
    rintro ⟨i,hi,ha,hf⟩
    refine ⟨i,hi,ha,?_⟩
    rintro ⟨he,hb,hh⟩
    exact hf ⟨he,hb,hh hi⟩
  unfold mark
  split_ifs <;> norm_num
  tauto

def guard (B h o : ℕ) (R I a : ℝ) (i : ℕ) (s : Finset (ZMod N)) :=
  caps B h R i s ∧ tight i s a ∧ (i ≤ o → tight i s I)

theorem open_set {i : ℕ} {s : Finset (ZMod N)} (hi : i ≤ n)
    (hq : a < log N-3*time N n) (ht : tight i s a) : available s ≠ ∅ := by
  intro he
  have hl := ht.log_bound
  rw [he,card_empty,Nat.cast_zero,log_zero] at hl
  linarith [time_mono N hi]

theorem Scales.guarded (S : Scales N n B h a R)
    (hq : a < log N-3*time N n) (o : ℕ) (I : ℝ) :
    prob n (failedAt (guard (N := N) B h o R I a) (caps B h R) n) ≤ exp (-37*log N) := by
  apply S.failure
  exact fun i hi s hs => ⟨open_set hi.le hq hs.2.1,hs.2.1,hs.1⟩

theorem tight_mono {i : ℕ} {s : Finset (ZMod N)} (ht : tight i s I) (ha : I ≤ a) :
    tight i s a := ⟨ht.1.trans ha,ht.2.trans ha⟩

variable {u z : ℝ}

theorem start (S : Scales N n B h I R) (hq : I < log N-3*time N n)
    {T : Control (guard (N := N) B h o R I I) n V J} (L : LogControl T) (hb : 0 < b)
    (hi : tight 0 (∅ : Finset (ZMod N)) z)
    (he : extend N 0 n z (T.allowance b) ≤ I) :
    Chain N (guard (N := N) B h o R I I) n (exp (-37*log N)+penalty N V J b) := by
  apply Chain.loosen _ (add_le_add (S.guarded hq o I) le_rfl)
  apply Chain.initial _ L hb hi
  exact fun _ _ _ hc ht => ⟨hc,tight_mono ht he,fun _ => tight_mono ht he⟩

theorem advance {p y : ℝ} (S : Scales N n B h a R) (hq : a < log N-3*time N n)
    (previous : Chain N (guard (N := N) B h o R I u) (o+j) p)
    (F : Refinement (guard (N := N) B h o R I u) o j I y p)
    {T : Control (guard (N := N) B h o R I a) n V J} (L : LogControl T) (hb : 0 < b)
    (hj : o+j ≤ n) (hj' : 0 < j) (ha : u ≤ a) (hn : 0 ≤ y)
    (he : extend N (o+j) (n-(o+j)) (update N o j I (T.allowance b) y) (T.allowance b) ≤ a) :
    Chain N (guard (N := N) B h o R I a) n
      (p + F.price + (exp (-37*log N)+penalty N V J b)) := by
  apply Chain.loosen _ (add_le_add le_rfl (add_le_add (S.guarded hq o I) le_rfl))
  apply Chain.grow previous F _ L hb (fun _ hs => hs.2.2 le_rfl) hj _ hn
  · exact fun i hi _ _ hc ht => ⟨hc,tight_mono ht he,by omega⟩
  exact fun _ _ _ hs => ⟨hs.1,tight_mono hs.2.1 ha,hs.2.2⟩

end Witness

end Auxiliary
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Initial
variable {x y z v : ZMod N}

theorem available_zero (x : ZMod N) : x ∈ available (∅ : Finset (ZMod N)) ↔ x ≠ 0 := by
  simp [Legal]

theorem open_card (N : ℕ) [NeZero N] : (available (∅ : Finset (ZMod N))).card = N-1 := by
  have h : available (∅ : Finset (ZMod N)) = univ.erase 0 := by
    ext x
    rw [available_zero];simp
  rw [h,card_erase_of_mem (mem_univ _),card_univ,ZMod.card]

def bad (v : ZMod N) :=
  ({0,v,-v,v+v} : Finset (ZMod N)) ∪
    ({0,v,v+v} : Finset (ZMod N)).biUnion (fun z => univ.filter (fun x => x+x=z))

theorem bad_card (v : ZMod N) : (bad v).card ≤ 10 := by
  have h3 : ({0,v,v+v} : Finset (ZMod N)).card ≤ 3 := by
    have h := card_insert_le v ({v+v}:Finset _)
    rw [card_singleton] at h
    exact (card_insert_le _ _).trans (Nat.add_le_add_right h 1)
  have h4 : ({0,v,-v,v+v} : Finset (ZMod N)).card ≤ 4 := by
    rw [insert_comm v,insert_comm]
    exact (card_insert_le _ _).trans (Nat.add_le_add_right h3 1)
  apply (card_union_le _ _).trans
  refine Nat.add_le_add h4 (show _ ≤ 6 from ?_)
  apply card_biUnion_le.trans
  have h : ∀ z ∈ ({0,v,v+v} : Finset (ZMod N)),
      (univ.filter (fun x => x+x=z)).card ≤ 2 :=
    fun z _ => by simpa [two_mul] using congruence_count (N := N) 2 (by decide) z
  apply (sum_le_sum h).trans
  simp only [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right 2 h3

structure Generic (v x : ZMod N) : Prop where
  nx : x ≠ 0
  nv : x ≠ v
  refl : v-x ≠ 0 ∧ v-x ≠ v ∧ x ≠ v-x
  plus : x+v ≠ 0 ∧ x+v ≠ v ∧ x ≠ x+v
  minus : x-v ≠ 0 ∧ x-v ≠ v ∧ x ≠ x-v
  different : v-x ≠ x+v ∧ v-x ≠ x-v

theorem generic (hv : v ≠ 0) (hx : x ∉ bad v) : Generic v x := by
  have he : x ∉ ({0,v,-v,v+v}:Finset _) := fun h => hx (mem_union_left _ h)
  have hh : x+x ∉ ({0,v,v+v}:Finset _) := fun h =>
    hx (mem_union_right _ (mem_biUnion.mpr ⟨x+x,h,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩))
  simp only [mem_insert,mem_singleton,not_or] at he hh
  obtain ⟨h1,h2,h3,h4⟩ := he
  obtain ⟨h5,h6,h7⟩ := hh
  refine ⟨h1,h2,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,?_,?_⟩
  all_goals intro he
  · exact h2 (by linear_combination -he)
  · exact h1 (by linear_combination -he)
  · exact h6 (by linear_combination he)
  · exact h3 (by linear_combination he)
  · exact h1 (by linear_combination he)
  · exact hv (by linear_combination -he)
  · exact h2 (by linear_combination he)
  · exact h4 (by linear_combination he)
  · exact hv (by linear_combination he)
  · exact h5 (by linear_combination -he)
  · exact h7 (by linear_combination -he)
end Initial

end Auxiliary
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Initial
variable (R : Row N) (x : ZMod N)

def choices := match R.kind with
  | .ordinary => ({R.root-x,x+R.root,x-R.root} : Finset (ZMod N))
  | .difference => {x+R.root,x-R.root}
  | .reflection => {R.root-x}
  | .involution => {R.root-x,x+R.root}

def fiber := R.edges.filter fun p => p.1=x

theorem fiber_le :
    fiber R x ⊆ (choices R x).image (fun y => (x,y)) := by
  rintro ⟨u,v⟩ hp
  obtain ⟨he,hx⟩ := mem_filter.mp hp
  change u=x at hx
  subst u
  have hh : x+v=R.root ∨ x+R.root=v ∨ v+R.root=x := (mem_filter.mp (R.subset he)).2.2.2.2.2.2
  have hr : x+v=R.root → v=R.root-x := fun h => by rw [← h];abel
  have ht : v+R.root=x → v=x-R.root := fun h => by rw [← h];abel
  refine mem_image.mpr ⟨v,?_,rfl⟩
  unfold choices
  unfold Row.edges at he
  cases hk : R.kind <;> rw [hk] at he <;> simp only [mem_insert,mem_singleton]
  · grind
  · have h : x+R.root=v ∨ v+R.root=x := (mem_filter.mp he).2
    grind
  · exact hr (mem_filter.mp he).2
  have hs : x-R.root=x+R.root := by
    rw [sub_eq_add_neg,← R.typeAt.mp hk]
  grind

theorem fiber_eq (hx : Generic R.root x) :
    fiber R x = (choices R x).image (fun y => (x,y)) := by
  apply Subset.antisymm (fiber_le _ _)
  have hf : (x,R.root-x) ∈ link R.root := mem_filter.mpr
    ⟨mem_univ _,hx.refl.2.2,hx.nx,hx.refl.1,hx.nv,hx.refl.2.1,Or.inl (by simp)⟩
  have hp : (x,x+R.root) ∈ link R.root := mem_filter.mpr
    ⟨mem_univ _,hx.plus.2.2,hx.nx,hx.plus.1,hx.nv,hx.plus.2.1,Or.inr (Or.inl rfl)⟩
  have hm : (x,x-R.root) ∈ link R.root := mem_filter.mpr
    ⟨mem_univ _,hx.minus.2.2,hx.nx,hx.minus.1,hx.nv,hx.minus.2.1,Or.inr (Or.inr (by simp))⟩
  intro p h
  obtain ⟨y,hy,rfl⟩ := mem_image.mp h
  refine mem_filter.mpr ⟨?_,rfl⟩
  unfold choices at hy
  unfold Row.edges
  cases hk : R.kind <;> rw [hk] at hy <;> simp only [mem_insert,mem_singleton] at hy
  · rcases hy with rfl|rfl|rfl <;> assumption
  · rcases hy with rfl|rfl
    · exact mem_filter.mpr ⟨hp,Or.inl rfl⟩
    exact mem_filter.mpr ⟨hm,Or.inr (by simp)⟩
  · subst y
    exact mem_filter.mpr ⟨hf,by simp⟩
  rcases hy with rfl|rfl <;> assumption

end Initial

end Auxiliary
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Initial
variable (R : Row N) (x : ZMod N)

theorem upper : R.weight * (fiber R x).card ≤ 3 := by
  have hh := (card_le_card (fiber_le R x)).trans card_image_le
  apply le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hh) R.positive.le)
  have hc (u v : ZMod N) : ({u,v} : Finset _).card ≤ 2 := (card_insert_le _ _).trans (by simp)
  unfold Row.weight choices
  cases R.kind
  · have h := (card_insert_le (R.root-x) ({x+R.root,x-R.root}:Finset _)).trans
      (Nat.add_le_add_right (hc _ _) 1)
    simp only [one_mul]
    exact_mod_cast h
  · have h : (({x+R.root,x-R.root}:Finset _).card:ℝ) ≤ 2 := by exact_mod_cast hc _ _
    linarith
  · norm_num
  have h : (({R.root-x,x+R.root}:Finset _).card:ℝ) ≤ 2 := by exact_mod_cast hc _ _
  linarith

theorem exact_weight (hx : Generic R.root x) : R.weight * (fiber R x).card = 3 := by
  have hi : Function.Injective (fun y : ZMod N => (x,y)) := fun _ _ he => (Prod.mk.inj he).2
  rw [fiber_eq R x hx,card_image_of_injective _ hi]
  have ht : R.kind ≠ .involution → x+R.root ≠ x-R.root := by
    intro hn he
    apply hn
    apply R.typeAt.mpr
    rw [sub_eq_add_neg] at he
    exact add_left_cancel he
  have hd : R.root-x ∉ ({x+R.root,x-R.root} : Finset _) := by
    simp [hx.different.1,hx.different.2]
  unfold Row.weight choices
  cases hk : R.kind
  · have he := ht (by rw [hk];decide)
    norm_num [card_insert_of_notMem hd,he]
  · have he := ht (by rw [hk];decide)
    norm_num [he]
  · norm_num
  norm_num [hx.different.1]

theorem inner_zero : R.pairs ∅ = R.edges := by
  apply filter_true_of_mem
  intro p hp
  have h := (mem_filter.mp (R.subset hp)).2
  exact ⟨(available_zero _).mpr h.2.1,(available_zero _).mpr h.2.2.1⟩

theorem row_sum : R.weight * R.H ∅ = ∑ x, R.weight*(fiber R x).card := by
  rw [R.H_count,inner_zero,← mul_sum,← Nat.cast_sum]
  unfold fiber
  rw [sum_card_fiberwise_eq_card_filter]
  simp

theorem upper_sum : R.weight * R.H ∅ ≤ 3*N := by
  rw [row_sum]
  simpa [ZMod.card,mul_comm] using sum_le_sum (s := univ) (fun x _ => upper R x)

theorem lower_sum : 3*((N:ℝ)-10) ≤ R.weight * R.H ∅ := by
  let A := (univ : Finset (ZMod N)) \ bad R.root
  have he : N ≤ A.card + 10 := by
    have hh := bad_card R.root
    unfold A
    rw [card_sdiff_of_subset (subset_univ _),card_univ,ZMod.card]
    omega
  have ha : (N:ℝ) ≤ A.card + 10 := by exact_mod_cast he
  rw [row_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ A)
    (fun _ _ _ => mul_nonneg R.positive.le (Nat.cast_nonneg _)))
  rw [sum_congr rfl (fun x hx => exact_weight R x (generic R.nonzero (mem_sdiff.mp hx).2)),
    sum_const,nsmul_eq_mul]
  linarith

end Initial

end Auxiliary
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Initial
variable (R : Row N)

theorem first : R.u 0 ∅ = 0 := by
  unfold Row.u ratio
  rw [R.D_count]
  simp [crosses]

theorem available_real (N : ℕ) [NeZero N] :
    ((available (∅ : Finset (ZMod N))).card:ℝ) = N-1 := by
  rw [open_card,Nat.cast_sub (NeZero.pos N),Nat.cast_one]

theorem deviation {q W : ℝ} (hq : 2 ≤ q)
    (hl : 3*(q-10) ≤ W) (hu : W ≤ 3*q) :
    |(q/2)*W/(q-1)^2 - 3/2| ≤ 60/q := by
  have hp : 0 < q := by linarith
  have ht : 0 < q-1 := by linarith
  rw [abs_le]
  constructor
  · field_simp
    nlinarith [mul_le_mul_of_nonneg_left hl (sq_nonneg q),
      mul_nonneg (sub_nonneg.mpr hq) (show 0 ≤ q-1 by linarith)]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hu (sq_nonneg q),
    mul_nonneg (sub_nonneg.mpr hq) (show 0 ≤ q-1 by linarith)]

theorem last (hn : 2 ≤ N) : |R.z 0 ∅| ≤ 60/(N:ℝ) := by
  unfold Row.z ratio
  rw [available_real]
  convert deviation (by exact_mod_cast hn) (lower_sum R) (upper_sum R) using 2
  ring

theorem logarithm (hn : 2 ≤ N) :
    |logRow 0 (∅ : Finset (ZMod N))| ≤ 60/(N:ℝ) := by
  have h : 2 ≤ (N:ℝ) := by exact_mod_cast hn
  have hp : 0 < (N:ℝ) := by linarith
  have ht : 0 < (N:ℝ)-1 := by linarith
  simp only [logRow,available_real,Nat.cast_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,mul_zero,zero_div,add_zero]
  rw [abs_of_nonpos (sub_nonpos.mpr (log_le_log ht (by linarith))),neg_sub,← log_div hp.ne' ht.ne']
  apply (log_le_sub_one_of_pos (by positivity)).trans
  field_simp
  linarith

theorem empty (hn : 2 ≤ N) : tight 0 (∅ : Finset (ZMod N)) (60/(N:ℝ)) := by
  refine ⟨error_le (by positivity) ?_,logarithm hn⟩
  intro R _
  rw [first,abs_zero,zero_add]
  exact last R hn

end Initial

end Auxiliary
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Witness
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ : ℝ}

theorem neighbors_bound (hx : x ∈ available s) :
    1 + ((neighbors s x).card : ℝ) ≤ d2 (link x) s + 4 := by
  let D := (available s).filter (fun y => x+x=y ∨ y+y=x)
  have hs : neighbors s x ⊆ (crosses (link x) s).image Prod.snd ∪ D := by
    intro y hy
    obtain ⟨ha,hn,hc⟩ := mem_filter.mp hy
    rcases (link_conflict hx ha (Ne.symm hn)).mp hc with ⟨z,hz,hl⟩|hd
    · exact mem_union_left _ (mem_image.mpr ⟨(z,y),mem_filter.mpr ⟨hl,hz,ha⟩,rfl⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨ha,hd⟩)
  have he := (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_image_le (doubling_degree s x)))
  rw [d2_count]
  exact_mod_cast (show 1+(neighbors s x).card ≤ (crosses (link x) s).card+4 by omega)

theorem degree (ht : tight j s 1) (hq : available s ≠ ∅)
    (hd : Row.r N j + 4/((available s).card:ℝ) ≤ δ) : DegreeCap δ s := by
  refine ⟨hq,?_⟩
  intro y hy
  have hp : 0 < ((available s).card:ℝ) := by exact_mod_cast card_pos.mpr (ne_empty_iff_nonempty.mp hq)
  apply (neighbors_bound hy).trans
  rw [← div_le_iff₀ hp,add_div]
  exact (add_le_add (full_link_bound (available_ne_zero hy) ht) le_rfl).trans hd

theorem overlap_at (hs : caps B h R j s) (x : ZMod N) :
    ((plusRow s x ∩ minusRow s x).card:ℝ) ≤ overlap h R :=
  (Nat.cast_le.mpr (hs.2.2.2 x).1).trans (overlap_bound j)

theorem nonempty (hs : caps B h R j s)
    (hq : ((54*target N j h 1 4 R+2:ℕ):ℝ) < (available s).card) :
    (ordinarySet s).Nonempty := by
  by_contra hn
  have he := hs.2.2.1
  rw [not_nonempty_iff_eq_empty.mp hn,sdiff_empty] at he
  exact not_lt.mpr (Nat.cast_le.mpr he) hq

theorem local_bounds (hs : caps B h R j s) (ht : tight j s a) (hj : j ≤ n)
    (ha : a ≤ 1) (hq : a < log N-3*time N n)
    (he : ((54*target N j h 1 4 R+2:ℕ):ℝ) < minimum N n a)
    (hd : Row.r N j + 4/minimum N n a ≤ δ) (hh : δ ≤ 1/2) :
    (ordinarySet s).Nonempty ∧ Paths.LocalRows s B (overlap h R) δ ∧ legalSize j s := by
  have ho := open_set hj hq ht
  have hm := ht.minimum_le ho hj
  refine ⟨nonempty hs (he.trans_le hm),⟨hs.2.1,degree (tight_mono ht ha) ho ?_,hh,
    fun x _ => overlap_at hs x⟩,ht.size.resolve_right (not_lt.mpr ha)⟩
  apply le_trans _ hd
  exact add_le_add le_rfl (div_le_div_of_nonneg_left (by norm_num) (by unfold minimum;positivity) hm)

end Witness

end Auxiliary
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Witness
variable {s : Finset (ZMod N)} {x : ZMod N}

def maximum (N i : ℕ) (a : ℝ) := exp (log N - 3*time N i + a)

theorem available_bounds (ht : tight j s a) (hq : available s ≠ ∅) :
    minimum N j a ≤ (available s).card ∧ ((available s).card:ℝ) ≤ maximum N j a := by
  refine ⟨ht.minimum_le hq le_rfl,?_⟩
  have hp : 0 < ((available s).card:ℝ) := by exact_mod_cast card_pos.mpr (ne_empty_iff_nonempty.mp hq)
  rw [← exp_log hp]
  apply exp_le_exp.mpr
  have hl := (abs_le.mp ht.2).2
  unfold logRow at hl
  rw [mul_div_assoc] at hl
  unfold time
  linarith

theorem ordinary_counts (ht : tight j s a) (hx : x ∈ ordinarySet s) :
    let q := ((available s).card:ℝ)
    |d2 (link x) s - 3*(j:ℝ)*q/N| ≤ a*(q/√(N:ℝ)) ∧
    |twiceD3 (link x) s/2 - 3*q^2/(2*N)| ≤ a*(q^2/N) := by
  intro q
  have hn : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  have hp : 0 < q := by unfold q;exact_mod_cast card_pos.mpr ⟨x,(mem_filter.mp hx).1⟩
  have hi := (ordinary_below hx j).trans ht.1
  have hu : |uRow j s x| ≤ a := (le_add_of_nonneg_right (abs_nonneg _)).trans hi
  have hz : |zRow j s x| ≤ a := (le_add_of_nonneg_left (abs_nonneg _)).trans hi
  have he : d2 (link x) s - 3*(j:ℝ)*q/N = uRow j s x * (q/√(N:ℝ)) := by
    change _ = (√(N:ℝ)*d2 (link x) s/q - 3*(j:ℝ)/√(N:ℝ)) * _
    field_simp
    rw [Real.sq_sqrt hn.le]
    ring
  have hf : twiceD3 (link x) s/2 - 3*q^2/(2*N) = zRow j s x * (q^2/N) := by
    change _ = ((N:ℝ)*(twiceD3 (link x) s/2)/q^2-3/2)*_
    field_simp
  rw [he,hf,abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ q/√(N:ℝ)),
    abs_of_nonneg (by positivity : 0 ≤ q^2/N)]
  exact ⟨mul_le_mul_of_nonneg_right hu (by positivity),mul_le_mul_of_nonneg_right hz (by positivity)⟩

end Witness

end Auxiliary
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Witness
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R d ρ : ℝ}

def lowD (N j : ℕ) (a : ℝ) := 3*j*minimum N j a/N - a*(maximum N j a/√(N:ℝ))
def highD (N j : ℕ) (a : ℝ) := 3*j*maximum N j a/N + a*(maximum N j a/√(N:ℝ))
def lowH (N j : ℕ) (a : ℝ) := 3*(minimum N j a)^2/(2*N) - a*((maximum N j a)^2/N)
def highH (N j : ℕ) (a : ℝ) := 3*(maximum N j a)^2/(2*N) + a*((maximum N j a)^2/N)

theorem limits (ht : tight j s a) (hx : x ∈ ordinarySet s) :
    lowD N j a ≤ d2 (link x) s ∧ d2 (link x) s ≤ highD N j a ∧
    lowH N j a ≤ twiceD3 (link x) s / 2 ∧ twiceD3 (link x) s / 2 ≤ highH N j a := by
  obtain ⟨hl,hu⟩ := available_bounds ht (ne_empty_iff_nonempty.mpr ⟨x,(mem_filter.mp hx).1⟩)
  obtain ⟨h1,h2⟩ := ordinary_counts ht hx
  have ha := (error_nonneg _ _).trans ht.1
  have h3 : 0 ≤ minimum N j a := (exp_pos _).le
  rw [abs_le] at h1 h2
  unfold lowD highD lowH highH
  refine ⟨?_,?_,?_,?_⟩
  · apply le_trans _ (show 3*j*((available s).card:ℝ)/N -
        a*((available s).card/√(N:ℝ)) ≤ d2 (link x) s by linarith)
    gcongr
  · apply le_trans (show d2 (link x) s ≤ 3*j*((available s).card:ℝ)/N +
        a*((available s).card/√(N:ℝ)) by linarith)
    gcongr
  · apply le_trans _ (show 3*((available s).card:ℝ)^2/(2*N) -
        a*(((available s).card:ℝ)^2/N) ≤ twiceD3 (link x) s/2 by linarith)
    gcongr
  apply le_trans (show twiceD3 (link x) s/2 ≤ 3*((available s).card:ℝ)^2/(2*N) +
    a*(((available s).card:ℝ)^2/N) by linarith)
  gcongr

def gapD (N j : ℕ) (a d : ℝ) := max (d-lowD N j a) (highD N j a-d)
def gapH (N j : ℕ) (a d ρ : ℝ) := max (d^2*ρ-lowH N j a) (highH N j a-d^2*ρ)

def correction (B h : ℕ) (R : ℝ) := overlap h R + 7*((B:ℝ)+2)+3

theorem degree_bounds (hs : caps B h R j s) (ht : tight j s a) (hx : x ∈ ordinarySet s) :
    lowD N j a - correction B h R ≤ graphDegree s x ∧ graphDegree s x ≤ highD N j a := by
  obtain ⟨hl,hu,_⟩ := limits ht hx
  have he := hs.2.1.graph_error hx (overlap_at hs x)
  unfold correction
  exact ⟨by linarith [(abs_le.mp he).1],(graph_upper hx).trans hu⟩

theorem terminal_degrees (hs : caps B h R j s) (ht : tight j s a) {η E D : ℝ}
    (hd : 0 < d) (hg : gapD N j a d + correction B h R ≤ d*η)
    (hm : gapH N j a d ρ + (54*target N j h 1 7 R+12:ℕ) + 6 ≤ d^2*η)
    (hE : d*(1+η) ≤ E) (hD : 2*d^2*(ρ+η) ≤ D)
    (v : ZMod N) (hv : v ∈ ordinarySet s) :
    graphDegree s v ≤ E ∧ 2*tripleDegree s v ≤ D ∧
      |graphDegree s v/d - 1| ≤ η ∧ |tripleDegree s v/d^2 - ρ| ≤ η := by
  obtain ⟨hl,hu,hl',hu'⟩ := limits ht hv
  apply host_degrees hs.2.1 hd _ hm hE hD v hv (overlap_at hs v) (Nat.cast_le.mpr (hs.2.2.2 v).2.1)
    (a := gapD N j a d)
  · rw [abs_le,gapD]
    exact ⟨by linarith [le_max_left (d-lowD N j a) (highD N j a-d)],
      (sub_le_sub hu le_rfl).trans (le_max_right _ _)⟩
  · rw [abs_le,gapH]
    exact ⟨by linarith [le_max_left (d^2*ρ-lowH N j a) (highH N j a-d^2*ρ)],
      (sub_le_sub hu' le_rfl).trans (le_max_right _ _)⟩
  unfold correction at hg
  linarith

end Witness

end Auxiliary
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Witness
variable {s : Finset (ZMod N)} {B h k q : ℕ} {R d ρ Z δ : ℝ}

structure Box (N j B h : ℕ) (a R d b L : ℝ) : Prop where
  alive : a < log N - 3*time N j
  room : ((54*target N j h 1 4 R+2:ℕ):ℝ) < minimum N j a
  positive : 0 < d
  lower : 0 ≤ b
  upper : 0 ≤ L
  left : b*d ≤ lowD N j a - correction B h R
  right : highD N j a ≤ L*d

structure Levels (N q : ℕ) (L δ : ℝ) where
  levels : ℕ
  ξ : ℝ
  scale : 0 ≤ ξ
  small : (4*L)^q * δ^2 ≤ ξ^(q+2)
  volume : 3*(N:ℝ)^(((q+2:ℕ):ℝ)⁻¹) ≤ 2^levels * ξ

namespace Box
variable {L : ℝ} (C : Box N j B h a R d b L)

include C in
theorem live (hs : caps B h R j s) (ht : tight j s a) :
    (ordinarySet s).Nonempty :=
  nonempty hs (C.room.trans_le (ht.minimum_le (open_set le_rfl C.alive ht) le_rfl))

include C in
theorem degree (hs : caps B h R j s) (ht : tight j s a) (x : ZMod N) (hx : x ∈ ordinarySet s) :
    b ≤ graphDegree s x/d ∧ graphDegree s x/d ≤ L :=
  let hp := degree_bounds hs ht hx
  ⟨(le_div_iff₀ C.positive).mpr (C.left.trans hp.1),
   (div_le_iff₀ C.positive).mpr (hp.2.trans C.right)⟩

theorem volume (D : Levels N q L δ) (s : Finset (ZMod N)) :
    3*((ordinarySet s).card:ℝ)^(((q+2:ℕ):ℝ)⁻¹) ≤ 2^D.levels * D.ξ := by
  apply le_trans _ D.volume
  have he : (ordinarySet s).card ≤ N := by simpa [ZMod.card] using card_le_univ (ordinarySet s)
  gcongr

def drift (C : Box N j B h a R d b L) (hs : caps B h R j s) (ht : tight j s a) (D : Levels N q L δ) (hk : 0 < k)
    (hp : 0 < highD N j a) (he : 0 < 2*highH N j a) :
    DriftRows s k q d b δ where
  nonempty := C.live hs ht
  B := B
  rep := hs.2.1
  V := overlap h R
  positive := by unfold overlap;positivity
  overlap := fun x _ => overlap_at hs x
  E := 2*highH N j a
  ep := he
  pair := fun _ hx => by linarith [(limits ht hx).2.2.2]
  D := highD N j a
  dp := hp
  row := fun _ hx => (limits ht hx).2.1
  degree := C.positive
  lower := C.lower
  L := L
  upper := C.upper
  rows := C.degree hs ht
  half := hk
  levels := D.levels
  ξ := D.ξ
  scale := D.scale
  small := D.small
  max_input := volume D s

end Box

structure EndScale (N j B h k : ℕ) (a R d ρ Z b δ : ℝ) where
  L : ℝ
  box : Box N j B h a R d b L
  q : ℕ
  levels : Levels N q L δ
  η : ℝ
  E : ℝ
  D : ℝ
  γ : ℝ
  α : ℝ
  ε : ℝ
  rate : 0 ≤ γ
  noise : 0 ≤ ε
  mix : 0 ≤ ρ
  horizon : 0 ≤ Z
  slope : ρ*(2*Z+1) ≤ 1
  sparse : (Z+1)/d ≤ 1/4
  cap : 0 < D
  error : 0 ≤ α
  absorb : 2*α ≤ (3*γ+3*((Z+1)/d^2)*D)*ε
  taylor : E*(12*((Z+1)/d)^2)+(D/2)*(20*((Z+1)/d)^3) ≤ α
  bias : η*(Z+1) + η*(Z+1)^2 ≤ α
  graph : gapD N j a d + correction B h R ≤ d*η
  triple : gapH N j a d ρ + (54*target N j h 1 7 R+12:ℕ) + 6 ≤ d^2*η
  boundE : d*(1+η) ≤ E
  boundD : 2*d^2*(ρ+η) ≤ D
  steps : 0 < k
  mixing : (2*L+levels.levels)*levels.ξ ≤ γ

def EndScale.host (F : EndScale N j B h k a R d ρ Z b δ)
    (hs : caps B h R j s) (ht : tight j s a) : TraceHost s d ρ Z b δ k :=
  ⟨F.box.live hs ht,F.q,F.η,F.E,F.D,F.γ,F.α,F.ε,F.rate,F.noise,F.box.positive,
  F.mix,F.horizon,F.slope,F.sparse,F.cap,F.error,F.absorb,F.taylor,F.bias,
  terminal_degrees hs ht F.box.positive F.graph F.triple F.boundE F.boundD,
  F.box.lower,F.L,F.box.upper,F.box.degree hs ht,F.steps,F.levels.levels,F.levels.ξ,
  F.levels.scale,F.levels.small,Box.volume F.levels s,F.mixing⟩

end Witness

end Auxiliary
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Witness
variable {B h k q : ℕ} {R d L δ : ℝ}

def maxGrowth (N j : ℕ) (a D E : ℝ) :=
  2 / √(N:ℝ) + (1/minimum N j a)*(2*D) + (√(N:ℝ)/(minimum N j a)^2)*(2*E)

theorem growth_max {s : Finset (ZMod N)} (ht : tight j s a) (hq : available s ≠ ∅)
    {D E : ℝ} (hd : 0 ≤ D) (he : 0 ≤ E) : growth s D E ≤ maxGrowth N j a D E := by
  have hl := ht.minimum_le hq le_rfl
  have hm : 0 < minimum N j a := exp_pos _
  unfold growth maxGrowth
  gcongr

theorem guarded_status (ha : 0 ≤ a) (hq : a < log N-3*time N n) :
    Status (guard (N := N) B h o R I a) n B a (overlap h R) :=
  status ha (fun _ hi _ hs => ⟨open_set hi.le hq hs.2.1,hs.2.1,hs.1⟩)

structure TraceScale (N n j B h k : ℕ) (a R d b δ L : ℝ) where
  box : Box N j B h a R d b L
  half : 0 < k
  positive : 0 < δ
  β : ℝ
  g : ℝ
  scale : 0 ≤ β
  gap : 0 < g
  slack : β+g ≤ 1/2
  length : 4+4*g ≤ ((2*k:ℕ):ℝ)*g
  start : 0 < j
  exponent : 3*time N j = β*log N
  low : -log N/2 ≤ log j+(-log N+a+3*((4*(2*k):ℕ):ℝ)*((n:ℝ)/N))
  high : (j:ℝ)*exp ((-log N+a+3*((4*(2*k):ℕ):ℝ)*((n:ℝ)/N))+2*time N j) ≤ 1

namespace TraceScale
variable (F : TraceScale N n j B h k a R d b δ L)

def build (F : TraceScale N n j B h k a R d b δ L) (H : Status (guard (N := N) B h o R I a) n B a (overlap h R)) (hj : j ≤ n) :
    Moment (guard (N := N) B h o R I a) j k d b δ where
  τ := time N
  err := fun _ => orbitError N n (4*(2*k)) B a (overlap h R)
  η := a
  jump := (n:ℝ)/N
  h := 4*(2*k)
  b := F.β
  g := F.g
  guard := H.guard hj _
  positive := F.box.positive
  lower := F.box.lower
  threshold := F.positive
  degree := fun _ hs => ⟨F.box.live hs.1 hs.2.1,
    fun i hi => (F.box.degree hs.1 hs.2.1 i hi).1⟩
  half := F.half
  capacity := le_rfl
  scale := F.scale
  gap := F.gap
  slack := F.slack
  length := F.length
  time := F.start
  exponent := F.exponent
  low := F.low
  high := F.high

def total :=
  momentCost N (2*k) j (time N j) (-log N+a+3*((4*(2*k):ℕ):ℝ)*((n:ℝ)/N))
    (j*orbitError N n (4*(2*k)) B a (overlap h R)) F.g

def price (p : ℝ) := (F.total / d^(2*k) - b^(2*k)*(1-p)) / δ^(2*k)

theorem excess_bound (H : Status (guard (N := N) B h o R I a) n B a (overlap h R))
    (hj : j ≤ n) {p : ℝ} (hp : Chain N (guard B h o R I a) n p) :
    (F.build H hj).excess ≤ F.price p := by
  have he : (F.build H hj).cost = F.total := by
    simp only [build,Moment.cost,total,sum_const,card_range,nsmul_eq_mul]
  have hπ := (loss_mono hj).trans hp.bound
  unfold loss at hπ
  unfold Moment.excess price
  rw [he]
  have hd := F.positive
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact sub_le_sub le_rfl (mul_le_mul_of_nonneg_left (by linarith)
    (pow_nonneg F.box.lower _))

end TraceScale
end Witness

end Auxiliary
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Witness
variable {B h : ℕ} {R p y : ℝ}

def boundary (B h : ℕ) (R d L : ℝ) (l : ℕ) (ξ : ℝ) :=
  d*((2*L+l)*ξ) + overlap h R + 7*((B:ℝ)+2)+3

structure RestartScale (N o j B h : ℕ) (R I a p y : ℝ) (err : ℕ → ℝ) where
  q : ℕ
  d : ℕ → ℝ
  c : ℕ → ℝ
  δ : ℕ → ℝ
  k : ℕ → ℕ
  r : ℕ → ℝ
  ω : ℕ → ℝ
  e : ℕ → ℝ
  L : ℕ → ℝ
  K : ℝ
  b : ℝ
  hb : 0 < b
  hi : 0 ≤ I
  hc : 0 ≤ K
  nonneg : 0 ≤ a
  openAt : a < log N-3*time N (o+j)
  hw : ∀ l < j, 0 ≤ ω (o+l)
  hr : ∀ l < j, 0 ≤ r l
  positive : ∀ l < j, 0 < highD N (o+l) a ∧ 0 < 2*highH N (o+l) a
  F : ∀ i ∈ interval o j, TraceScale N (o+j) i B h (k i) a R (d i) (c i) (δ i) (L i)
  D : ∀ i ∈ interval o j, Levels N q (L i) (δ i)
  fast : ∀ l, ∀ hl : l < j,
    let A := D (o+l) (mem_image.mpr ⟨l,mem_range.mpr hl,rfl⟩)
    maxGrowth N (o+l) a (boundary B h R (d (o+l)) (L (o+l)) A.levels A.ξ)
      (2*highH N (o+l) a) ≤ r l
  slow : ∀ l < j, maxGrowth N (o+l) a (highD N (o+l) a)
    (2*highH N (o+l) a) ≤ r l + K*ω (o+l)
  ht : ∀ l, ∀ hl : l ∈ interval o j, p + (F l hl).price p ≤ e l
  bound : ∀ l ≤ j, limitError N q l I b K r (fun i => err (o+i)) ≤ y

theorem below {i : ℕ} (hl : i ∈ interval o j) : i ≤ o+j := by
  obtain ⟨l,hm,rfl⟩ := mem_image.mp hl
  exact Nat.add_le_add_left (mem_range.mp hm).le o

def RestartScale.build (P : Chain N (guard B h o R I a) (o+j) p)
    (T : TimeBudget (guard (N := N) B h o R I a) (o+j) V J)
    (S : RestartScale N o j B h R I a p y T.bias) :
    Refinement (guard (N := N) B h o R I a) o j I y p where
  q := S.q
  d := S.d
  c := S.c
  δ := S.δ
  h := S.k
  r := S.r
  ω := S.ω
  e := S.e
  K := S.K
  b := S.b
  V := V
  J := J
  hb := S.hb
  hi := S.hi
  hc := S.hc
  T := T
  hw := S.hw
  hrows := by
    intro i hi s hs
    have hm : o+i ∈ interval o j := mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩
    let F := S.F (o+i) hm
    let D := S.D (o+i) hm
    let C := F.box.drift hs.1 hs.2.1 D F.half (S.positive i hi).1 (S.positive i hi).2
    have ho := open_set (below hm) S.openAt hs.2.1
    refine ⟨C,S.hr i hi,S.hw i hi,?_,?_⟩
    · exact (growth_max hs.2.1 ho C.corrected_nonneg C.ep.le).trans (S.fast i hi)
    exact (growth_max hs.2.1 ho C.dp.le C.ep.le).trans (S.slow i hi)
  B := fun l hl => (S.F l hl).build (guarded_status S.nonneg S.openAt) (below hl)
  ht := fun l hl => (add_le_add le_rfl ((S.F l hl).excess_bound
    (guarded_status S.nonneg S.openAt) (below hl) P)).trans (S.ht l hl)
  bound := S.bound

end Witness

end Auxiliary
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Witness

structure Config where
  B : ℕ
  h : ℕ
  o : ℕ
  R : ℝ
  I : ℝ
  a : ℝ

def Config.guarded (U : Config) (N : ℕ) [NeZero N] : ℕ → Finset (ZMod N) → Prop :=
  guard U.B U.h U.o U.R U.I U.a

def EndScale.rad {N j B h k : ℕ} {R d ρ Z δ : ℝ} (F : EndScale N j B h k a R d ρ Z b δ) :=
  F.E*(2/d) + 4*((Z+1)/d^2)*(F.D/2) + 2*F.α

def EndScale.rateSum {N j B h k : ℕ} {R d ρ Z δ : ℝ}
    (F : EndScale N j B h k a R d ρ Z b δ) :=
  3*F.γ+3*((Z+1)/d^2)*F.D

structure FinalScale (N j k M depth : ℕ) (U : Config) (p d b δ C price z : ℝ) where
  ρ : ℝ
  Z : ℝ
  F : EndScale N j U.B U.h k U.a U.R d ρ Z b δ
  A : TraceScale N j j U.B U.h k U.a U.R d b δ F.L
  nonneg : 0 ≤ U.a
  size : maximum N j U.a ≤ 2*N*p
  horizon : 4 ≤ log (1+d)
  trace : A.price price ≤ z
  small : d/M * exp 2 * 2 ≤ 1
  grid : scalarGrid ρ (d/M) M ≤ Z
  radius : ((N:ℝ)^(((F.q+2:ℕ):ℝ)⁻¹)+1)*(F.ε * exp ((3*exp (2+F.rad)*F.rateSum)*Z)) ≤ 1
  cost : C = 2*exp (2+F.rad)
  power : ℕ
  width : 8*(2*exp (2+F.rad))^2*(F.E+F.D*beta d M) ≤ ((power:ℝ)+1)*d
  trunc : (1/2:ℝ)^depth * (1+d)^(power+2) ≤ 1/(16*d)

namespace FinalScale
variable {k M depth : ℕ} {U : Config} {p d δ C price z : ℝ}
    (S : FinalScale N j k M depth U p d b δ C price z)

include S in
theorem charge (hp : Chain N (U.guarded N) j price) :
    ∃ B : Moment (U.guarded N) j k d b δ, B.excess ≤ z := by
  have H := guarded_status (B := U.B) (h := U.h) (R := U.R) (I := U.I) (o := U.o)
    S.nonneg S.F.box.alive
  exact ⟨S.A.build H le_rfl,(S.A.excess_bound H le_rfl hp).trans S.trace⟩

include S in
theorem terminal (s : Finset (ZMod N)) (hs : U.guarded N j s) :
    Legal s ∧ ((available s).card : ℝ) ≤ 2*N*p ∧ 4 ≤ log (1+d) ∧
    ∃ (ρ Z : ℝ) (B : TraceHost s d ρ Z b δ k),
      d / M * exp 2 * 2 ≤ 1 ∧ scalarGrid ρ (d / M) M ≤ Z ∧
      (((ordinarySet s).card : ℝ)^B.p⁻¹+1) *
        (B.ε * exp ((3*exp (2+B.radius)*B.κ)*Z)) ≤ 1 ∧
      C = 2*exp (2+B.radius) ∧
      ∃ a : ℕ, 8*(2*exp (2+B.radius))^2*(B.E+B.D*beta d M) ≤ ((a:ℝ)+1)*d ∧
        (1/2:ℝ)^depth * (1+d)^(a+2) ≤ 1/(16*d) := by
  have ht := hs.2.1
  have hq := open_set le_rfl S.F.box.alive ht
  refine ⟨hs.1.1.1,(available_bounds ht hq).2.trans S.size,S.horizon,S.ρ,S.Z,
    S.F.host hs.1 ht,S.small,S.grid,?_,S.cost,S.power,S.width,S.trunc⟩
  apply le_trans _ S.radius
  change (((ordinarySet s).card : ℝ)^(((S.F.q+2:ℕ):ℝ)⁻¹)+1) *
    (S.F.ε * exp ((3*exp (2+S.F.rad)*S.F.rateSum)*S.Z)) ≤ _
  have he : (ordinarySet s).card ≤ N := by simpa [ZMod.card] using card_le_univ (ordinarySet s)
  have hn := S.F.noise
  gcongr

end FinalScale
end Witness

end Auxiliary
end
end Response.SumFree

namespace Response.SumFree
open Finset Protected Filter Paths Auxiliary.Witness
noncomputable section

theorem bennett_of_scales
    (r p d : ℕ → ℝ) (U : ℕ → Config)
    (depth M : ℕ → ℕ) (C b δ : ℕ → ℝ) (w : ℕ → ℕ)
    (z : ℕ → ℝ) (hz : Tendsto z atTop (nhds 0))
    (price : ℕ → ℝ) (hprice : Tendsto price atTop (nhds 0))
    (hr : ∀ᶠ k in atTop, 0 ≤ r k)
    (hsmall : Tendsto (fun k => r k / Real.log (parameter k)) atTop (nhds 0))
    (hscale : ∀ᶠ k in atTop, 0 < p k ∧ d k = 3*(cutoff r k : ℝ)*p k ∧
      Real.log (1+d k) ≤ 2*r k)
    (hsize : ∀ᶠ k in atTop, 4 * (Fintype.card (Residues k) : ℝ)^2 ≤ M k)
    (hchain : ∀ᶠ k in atTop, Auxiliary.Chain (2*(k+1))
      ((U k).guarded (2*(k+1))) (cutoff r k) (price k))
    (hfinal : ∀ᶠ k in atTop, Nonempty (FinalScale (2*(k+1)) (cutoff r k)
      (w k) (M k) (depth k) (U k) (p k) (d k) (b k) (δ k) (C k) (price k) (z k)))
    (hl : ∀ᶠ k in atTop,
      restricted ((U k).guarded (2*(k+1)))
        (badRate (fun s => graphCharge (d k) (C k) (M k) (depth k) s))
        (cutoff r k) 0 ∅ ≤ 1/(16*d k)) :
    Bennett := by
  let g := fun k => (U k).guarded (2*(k+1))
  have he : ∀ k, trackingGuard r g k = g k := by
    intro k
    funext i s
    exact propext ⟨fun h => h.1,fun h => ⟨h,fun _ => h.1.1.2⟩⟩
  refine bennett_of_restarts r p d g depth M (fun k _ => C k) b δ w ?_ z hz ?_
    hr hsmall hscale hsize price hprice ?_ ?_ ?_
  · filter_upwards [hfinal] with k hk
    obtain ⟨S⟩ := hk
    exact ⟨S.F.box.lower,S.A.positive⟩
  · filter_upwards [hchain,hfinal] with k hp hk
    obtain ⟨S⟩ := hk
    rw [he]
    exact S.charge hp
  · filter_upwards [hchain] with k hk
    rw [he]
    exact hk
  · filter_upwards [hfinal] with k hk
    obtain ⟨S⟩ := hk
    rw [he]
    intro s hs
    have hu : 4*parameter k*p k = 2*((2*(k+1):ℕ):ℝ)*p k := by
      unfold parameter
      push_cast
      ring
    rw [hu]
    exact S.terminal s hs
  filter_upwards [hfinal,hl] with k hk ht
  obtain ⟨S⟩ := hk
  rw [he]
  exact ⟨S.F.box.positive,ht⟩

end
end Response.SumFree
