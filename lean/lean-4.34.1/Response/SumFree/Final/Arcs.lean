module

public import Response.SumFree.Final.Transport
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

variable {z : ZMod N}

theorem force_edge (hd : 1 ≤ d) (hl : 1 ≤ log (1+d)) (hc : 1 ≤ C)
    (hx : x ∈ ordinarySet s) (hy : y ∈ ordinarySet s) (hf : F ∈ through s x y)
    (hp : P ≠ F) (k : ℕ) (z : ZMod N) :
    kernel s d C m k y F z ∅ ≤ d^2 * kernel s d C m (k+1) x P z ∅ := by
  have hp' : 0 < d := by linarith
  obtain ⟨e,he,_,hr⟩ := from_via hx hy hf
  have hh : 1 ≤ d^2*mass d C m F := by rw [← hr,mass_eq he];exact raw_bound hd hl hc he
  let f := fun u B => if P ≠ B then mass d C m B * kernel s d C m k u B z ∅ else 0
  have hn : ∀ u B, 0 ≤ f u B := by
    intro u B
    unfold f
    split
    · exact mul_nonneg (mass_pos hp' _) (positive hp' _ _ _ _ _)
    exact le_rfl
  have hs := (single_le_sum (f := f y) (fun _ _ => hn y _) hf).trans
    (single_le_sum (f := fun u => ∑ B ∈ through s x u, f u B)
      (fun u _ => sum_nonneg fun _ _ => hn u _) hy)
  rw [advance hx]
  apply le_trans _ (mul_le_mul_of_nonneg_left hs (sq_nonneg _))
  have hv : f y F = mass d C m F * kernel s d C m k y F z ∅ := by simp [f,hp]
  rw [hv,← mul_assoc]
  exact le_mul_of_one_le_left (positive hp' _ _ _ _ _) hh

omit [NeZero m] in
theorem singleton_step (hd : 0 < d) {i : ℕ} (hi : i < k) :
    kernel s d C m (i+1) x P y Q ≤ bundle s d C m k x P y Q :=
  single_le_sum (f := fun a => kernel s d C m (a+1) x P y Q)
    (fun _ _ => positive hd _ _ _ _ _) (mem_range.mpr hi)

theorem digon (hd : 1 ≤ d) (hl : 1 ≤ log (1+d)) (hc : 1 ≤ C)
    (hx : x ∈ ordinarySet s) (hy : y ∈ ordinarySet s)
    (hf : F ∈ through s x y) (hp : P ∈ through s x y) (hn : F ≠ P) :
    1 ≤ d^6 * bundle s d C m 3 x ∅ x ∅ := by
  have hd' : 0 < d := by linarith
  have h1 := force_edge (m := m) hd hl hc hx hy hf (Ne.symm (through_pos hf)) 1 x
  rw [through_comm] at hp
  have h2 := force_edge (m := m) hd hl hc hy hx hp hn 0 x
  have hz : kernel s d C m 0 x P x ∅ = 1 := by simp [kernel,through_pos hp]
  rw [hz] at h2
  apply (h2.trans (mul_le_mul_of_nonneg_left h1 (sq_nonneg _))).trans
  rw [← mul_assoc,← pow_add]
  exact mul_le_mul (pow_le_pow_right₀ hd (by decide : 2+2 ≤ 6))
    (singleton_step hd' (by decide : 1 < 3)) (positive hd' _ _ _ _ _) (by positivity)

theorem triangle (hd : 1 ≤ d) (hl : 1 ≤ log (1+d)) (hc : 1 ≤ C)
    (hx : x ∈ ordinarySet s) (hy : y ∈ ordinarySet s) (hz : z ∈ ordinarySet s)
    (hf : F ∈ through s x y) (hp : P ∈ through s y z) (hq : Q ∈ through s x z)
    (hn : F ≠ P) (hn' : P ≠ Q) : 1 ≤ d^6 * bundle s d C m 3 x ∅ x ∅ := by
  have hd' : 0 < d := by linarith
  have h1 := force_edge (m := m) hd hl hc hx hy hf (Ne.symm (through_pos hf)) 2 x
  have h2 := force_edge (m := m) hd hl hc hy hz hp hn 1 x
  rw [through_comm] at hq
  have h3 := force_edge (m := m) hd hl hc hz hx hq hn' 0 x
  have h0 : kernel s d C m 0 x Q x ∅ = 1 := by simp [kernel,through_pos hq]
  rw [h0] at h3
  apply (h3.trans (mul_le_mul_of_nonneg_left
    (h2.trans (mul_le_mul_of_nonneg_left h1 (sq_nonneg _))) (sq_nonneg _))).trans
  rw [← mul_assoc,← mul_assoc,← pow_add,← pow_add]
  exact mul_le_mul_of_nonneg_left (singleton_step hd' (by decide : 2 < 3)) (by positivity)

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

variable {z : ZMod N} {T : Finset (ZMod N)}

theorem reroot (hz : z ∈ ordinarySet s) (he : e ∈ idealHost s ∅ z)
    (hx : x ∈ e.2) (hy : y ∈ insert z e.2) (hn : x ≠ y) :
    insert z e.2 ∈ through s x y := by
  rcases mem_insert.mp hy with rfl|hy
  · rw [through_comm]
    exact via he hx
  have hv := via he hx
  obtain ⟨_,_,⟨_,hh⟩|⟨u,hu,hh⟩⟩ := mem_filter.mp hv
  · have h : y ∈ ({z,x}:Finset _) := hh ▸ mem_insert_of_mem hy
    have hne : y ≠ z := fun ht => (ideal_member _ _ he).2.1 (ht ▸ hy)
    simp [hne,Ne.symm hn] at h
  have hy' : y ∈ ({z,x,u}:Finset _) := hh ▸ mem_insert_of_mem hy
  have hne : y ≠ z := fun ht => (ideal_member _ _ he).2.1 (ht ▸ hy)
  simp [hne,Ne.symm hn] at hy'
  subst u
  obtain ⟨_,hzx,hzy,hxy,ht⟩ := mem_filter.mp hu
  refine mem_filter.mpr ⟨mem_univ _,hn,Or.inr ⟨z,
    mem_filter.mpr ⟨hz,hxy,Ne.symm hzx,Ne.symm hzy,?_⟩,?_⟩⟩
  · unfold Triple at *
    rw [add_comm x z,add_comm y z]
    tauto
  rw [hh]
  ext a
  simp only [mem_insert,mem_singleton]
  tauto

structure Context (s T P : Finset (ZMod N)) : Prop where
  openSet : T ⊆ ordinarySet s
  parent : ∀ x ∈ T, ∀ y ∈ P ∪ T, x ≠ y → P ∈ through s x y ∧ y ∈ ordinarySet s


theorem root (hx : x ∈ ordinarySet s) : Context s {x} ∅ := by
  refine ⟨singleton_subset_iff.mpr hx,?_⟩
  simp

theorem child (hz : z ∈ ordinarySet s) (he : e ∈ idealHost s ∅ z) :
    Context s e.2 (insert e.1 e.2) := by
  have hh := ideal_member s z he
  rw [hh.1]
  refine ⟨hh.2.2.2.1,?_⟩
  intro x hx y hy hn
  have ht : y ∈ insert z e.2 := (mem_union.mp hy).elim id mem_insert_of_mem
  exact ⟨reroot hz he hx ht hn,(mem_insert.mp ht).elim (fun h => h.symm ▸ hz) (fun hy => hh.2.2.2.1 hy)⟩

theorem distinct (hd : 1 ≤ d) (hl : 1 ≤ log (1+d)) (hc : 1 ≤ C)
    (H : Context s T P) (hs : SafeRows s T)
    (hu : ∀ x ∈ T, d^6 * bundle s d C m 3 x ∅ x ∅ < 1)
    (he : e ∈ rows s T P) (hy : y ∈ e.2) : y ∉ P ∪ T := by
  intro hh
  obtain ⟨hx,hi⟩ := row_ideal hs e he
  have hn : e.1 ≠ y := fun h => (ideal_member _ _ hi).2.1 (h.symm ▸ hy)
  obtain ⟨hp,ha⟩ := H.parent e.1 hx y hh hn
  exact not_lt.mpr (digon hd hl hc (H.openSet hx) ha (via hi hy) hp (mem_filter.mp he).2)
    (hu _ hx)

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

variable {T : Finset (ZMod N)} {f : Event (ZMod N)}

theorem separated (hd : 1 ≤ d) (hl : 1 ≤ log (1+d)) (hc : 1 ≤ C)
    (H : Context s T P) (hs : SafeRows s T)
    (hu : ∀ x ∈ T, d^6 * bundle s d C m 3 x ∅ x ∅ < 1)
    (he : e ∈ rows s T P) (hf : f ∈ rows s T P) (hn : e ≠ f)
    (hy : y ∈ e.2) (hy' : y ∈ f.2) : False := by
  obtain ⟨hx,h1⟩ := row_ideal hs e he
  obtain ⟨hz,h2⟩ := row_ideal hs f hf
  have hv := (ideal_member _ _ h1).2.2.2.1 hy
  have h3 := via h1 hy
  have h4 := via h2 hy'
  by_cases heq : e.1 = f.1
  · have hh : insert e.1 e.2 ≠ insert f.1 f.2 :=
      fun h => hn (ideal_injective s e.1 e f h1 (by rw [heq];exact h2) h)
    rw [← heq] at h4 hh
    exact not_lt.mpr (digon hd hl hc (H.openSet hx) hv h3 h4 hh) (hu _ hx)
  have hn' : insert e.1 e.2 ≠ insert f.1 f.2 := by
    intro hh
    have hm : f.1 ∈ insert e.1 e.2 := by rw [hh];exact mem_insert_self _ _
    exact distinct hd hl hc H hs hu he ((mem_insert.mp hm).resolve_left (Ne.symm heq))
      (mem_union_right _ hz)
  rw [through_comm] at h4
  exact not_lt.mpr (triangle hd hl hc (H.openSet hx) hv (H.openSet hz) h3 h4
    (H.parent _ hx _ (mem_union_right _ hz) heq).1 hn' (mem_filter.mp hf).2) (hu _ hx)

omit [NeZero N] in
theorem rows_pairwise (L : List (Event (ZMod N))) (hl : L.Nodup)
    (h : ∀ e ∈ L, ∀ f ∈ L, e ≠ f → ∀ y ∈ e.2, y ∉ f.2) :
    (L.flatMap (fun e => e.2.toList)).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun _ _ => nodup_toList _,?_⟩
  induction L with
  | nil => exact List.Pairwise.nil
  | cons e L ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp hl
    refine List.pairwise_cons.mpr ⟨?_,ih ht ?_⟩
    · intro f hf y hy h'
      exact h e (by simp) f (List.mem_cons_of_mem _ hf)
        (fun he => hn (he.symm ▸ hf)) y (mem_toList.mp hy) (mem_toList.mp h')
    exact fun a ha b hb => h a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)

theorem passing (hd : 1 ≤ d) (hl : 1 ≤ log (1+d)) (hc : 1 ≤ C)
    (H : Context s T P) (hs : SafeRows s T)
    (hu : ∀ x ∈ T, d^6 * bundle s d C m 3 x ∅ x ∅ < 1) :
    safeMask s T P = true := by
  apply decide_eq_true
  refine ⟨hs,?_,?_⟩
  · apply rows_pairwise (rows s T P).toList (nodup_toList _)
    exact fun _ he _ hf hn _ hy =>
      separated hd hl hc H hs hu (mem_toList.mp he) (mem_toList.mp hf) hn hy
  intro y hy
  obtain ⟨e,he,hf⟩ := List.mem_flatMap.mp hy
  have hh := distinct hd hl hc H hs hu (mem_toList.mp he) (mem_toList.mp hf)
  exact ⟨fun ht => hh (mem_union_right _ ht),fun ht => hh (mem_union_left _ ht)⟩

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

variable {T : Finset (ZMod N)}

def bad (s : Finset (ZMod N)) (x : ZMod N) := mark (¬ SafeRows s {x})

def localBad (s : Finset (ZMod N)) (d C : ℝ) (m : ℕ) (x : ZMod N) :=
  bad s x + d^6*bundle s d C m 3 x ∅ x ∅

def badRows (s : Finset (ZMod N)) := ∑ x ∈ available s, bad s x

theorem bad_pos (s : Finset (ZMod N)) (x : ZMod N) : 0 ≤ bad s x := by
  unfold bad mark;split <;> norm_num

omit [NeZero m] in
theorem local_pos (hd : 0 < d) (x : ZMod N) : 0 ≤ localBad s d C m x :=
  add_nonneg (bad_pos _ _) (mul_nonneg (by positivity) (bundle_pos hd))

omit [NeZero m] in
theorem local_safe (hd : 0 < d) (hu : localBad s d C m x < 1) : SafeRows s {x} := by
  by_contra hn
  have ht := le_add_of_nonneg_right (a := bad s x) (mul_nonneg (by positivity : 0 ≤ d^6)
    (bundle_pos (s := s) (C := C) (m := m) (k := 3) (x := x) (y := x)
      (P := ∅) (Q := ∅) hd))
  have he : bad s x = 1 := by simp [bad,mark,hn]
  exact not_lt.mpr (he.ge.trans ht) hu

theorem bound_mask (hd : 1 ≤ d) (hl : 1 ≤ log (1+d)) (hc : 1 ≤ C)
    (H : Context s T P) : masked s T P ≤ ∑ x ∈ T, localBad s d C m x := by
  have hp : 0 < d := by linarith
  by_cases hn : 1 ≤ ∑ x ∈ T, localBad s d C m x
  · exact le_trans (by unfold masked;split <;> norm_num) hn
  have hr : ∀ x ∈ T, localBad s d C m x < 1 :=
    fun x hx => lt_of_le_of_lt (single_le_sum (fun y _ => local_pos hp y) hx) (lt_of_not_ge hn)
  have hs : SafeRows s T := fun x hx => local_safe hp (hr x hx) x (mem_singleton_self _)
  have hu : ∀ x ∈ T, d^6*bundle s d C m 3 x ∅ x ∅ < 1 := fun x hx =>
    lt_of_le_of_lt (le_add_of_nonneg_left (bad_pos s x)) (hr x hx)
  rw [masked,passing hd hl hc H hs hu]
  simpa using sum_nonneg (s := T) (fun x _ => local_pos (s := s) (C := C) (m := m) hp x)

theorem root_mask (hd : 1 ≤ d) (hl : 1 ≤ log (1+d)) (hc : 1 ≤ C)
    (hx : x ∈ available s) : masked s {x} ∅ ≤ localBad s d C m x := by
  by_cases hv : x ∈ ordinarySet s
  · simpa using bound_mask (m := m) hd hl hc (root hv)
  have hp : 0 < d := by linarith
  have he : 1 ≤ localBad s d C m x := by
    by_contra! hu
    have hh := (local_safe hp hu) x (mem_singleton_self x)
    exact hv (mem_filter.mpr ⟨hx,hh.1.1,hh.1.2.1⟩)
  exact le_trans (by unfold masked;split <;> norm_num) he

theorem mask_bound (hd : 1 ≤ d) (hl : 1 ≤ log (1+d)) (hc : 1 ≤ C)
    (hh : ∀ x ∈ ordinarySet s, graphDegree s x ≤ E ∧ 2*tripleDegree s x ≤ D)
    {A : ℝ} (ha : rowCap d C E D m ≤ A) (hp : 0 ≤ A) :
    masks s d C m ≤ (1+A)*(badRows s + d^6*returns s d C m 3) := by
  have hd' : 0 < d := by linarith
  have hf : ∀ x, 0 ≤ localBad s d C m x := local_pos hd'
  have ht := (move hd' C hh _ hf).trans
    (mul_le_mul ha (sum_le_sum_of_subset_of_nonneg
      (show ordinarySet s ⊆ available s from filter_subset _ _) (fun x _ _ => hf x))
      (sum_nonneg fun x _ => hf x) hp)
  have he : total s d C m (masked s) ≤ A*(∑ x ∈ available s, localBad s d C m x) := by
    apply le_trans _ ht
    apply sum_le_sum
    intro x hx
    apply sum_le_sum
    intro e he
    exact mul_le_mul_of_nonneg_left (bound_mask hd hl hc (child hx he))
      (pathWeight_nonneg hd' _ _ _)
  apply (add_le_add (sum_le_sum (fun x hx => root_mask (m := m) hd hl hc hx)) he).trans
  rw [add_mul,one_mul]
  have h1 : (∑ x ∈ available s, localBad s d C m x) ≤ badRows s + d^6*returns s d C m 3 := by
    unfold localBad badRows returns
    rw [sum_add_distrib,← mul_sum]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => bundle_pos hd')) (by positivity))
  exact add_le_add h1 (mul_le_mul_of_nonneg_left h1 hp)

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

namespace Local
variable {z : ZMod N}

def present (s : Finset (ZMod N)) := s ∪ available s

def near (x : ZMod N) :=
  fixed N ∪ ({x+x} ∪ ((univ.filter (fun y => y+y=x)) ∪ (univ.filter (fun y => -(y+y)=x))))

def hazardSet (x : ZMod N) := (near x).filter (fun y => x ≠ -x ∧ y ≠ x ∧ y ≠ -x)

def options (x y : ZMod N) := ({x+y,x-y,y-x} : Finset (ZMod N))

def choices (x y : ZMod N) :=
  (options x y).filter (fun z => x ≠ -x ∧ y ≠ -y ∧ z ≠ -z ∧
    y ≠ x ∧ y ≠ -x ∧ z ≠ x ∧ z ≠ -x ∧ z ≠ y ∧ z ≠ -y)

def exception (s : Finset (ZMod N)) (x : ZMod N) :=
  x = -x ∨ (x ≠ -x ∧ {-x,x} ⊆ present s) ∨
    (∃ y ∈ hazardSet x, {x,y} ⊆ present s) ∨
    ∃ y, ∃ z ∈ choices x y, ({-y,y} ∪ {x,z}) ⊆ present s

theorem near_card (x : ZMod N) : (hazardSet x).card ≤ 7 := by
  have hp : (univ.filter fun y : ZMod N => y+y=x).card ≤ 2 :=
    by simpa [two_mul] using congruence_count 2 (by decide) x
  have hn : (univ.filter fun y : ZMod N => -(y+y)=x).card ≤ 2 :=
    by simp only [neg_eq_iff_eq_neg];simpa [two_mul] using congruence_count 2 (by decide) (-x)
  apply (card_filter_le _ _).trans
  unfold near
  exact (card_union_le _ _).trans (Nat.add_le_add (fixed_card N)
    ((card_union_le _ _).trans (Nat.add_le_add (card_singleton _).le
      ((card_union_le _ _).trans (Nat.add_le_add hp hn)))))

omit [NeZero N] in
theorem options_card (x y : ZMod N) : (choices x y).card ≤ 3 := by
  apply (card_filter_le _ _).trans
  unfold options
  exact (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans
    (Nat.add_le_add_right (card_singleton _).le 1)) 1)

theorem other (hx : clean s x) (hy : y ∈ present s) : y ≠ -x := by
  intro h
  subst y
  exact (mem_union.mp hy).elim hx.2.1 hx.2.2

theorem close (hx : clean s x) (ha : x ∈ available s)
    (hy : y ∈ present s) (hne : x ≠ y) (hn : y ∈ near x) : exception s x :=
  Or.inr (Or.inr (Or.inl ⟨y,mem_filter.mpr ⟨hn,hx.1,Ne.symm hne,other hx hy⟩,
    insert_subset (mem_union_right _ ha) (singleton_subset_iff.mpr hy)⟩))

theorem triple (hx : clean s x) (ha : x ∈ available s)
    (hy : y ∈ present s) (hz : z ∈ present s)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (ht : Triple x y z) (hb : ¬ clean s y) : exception s x := by
  by_cases he : y = -y
  · exact close hx ha hy hxy (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,he⟩))
  by_cases he' : z = -z
  · exact close hx ha hz hxz (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,he'⟩))
  by_cases hn : z = -y
  · subst z
    apply close hx ha hy hxy
    apply mem_union_right
    apply mem_union_right
    rcases ht with h|h|h
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,by linear_combination -h⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,by linear_combination -h⟩)
    exact False.elim (available_ne_zero ha (by linear_combination -h))
  have hu : -y ∈ present s := by
    by_contra h
    exact hb ⟨he,fun hv => h (mem_union_left _ hv),fun hv => h (mem_union_right _ hv)⟩
  have hw : z ∈ options x y := by
    simp only [options,mem_insert,mem_singleton]
    rcases ht with h|h|h
    · exact Or.inl h.symm
    · right;right;rw [← h];abel
    right;left;rw [← h];abel
  exact Or.inr (Or.inr (Or.inr ⟨y,z,mem_filter.mpr ⟨hw,hx.1,he,he',Ne.symm hxy,other hx hy,
    Ne.symm hxz,other hx hz,Ne.symm hyz,hn⟩,union_subset
      (insert_subset hu (singleton_subset_iff.mpr hy))
      (insert_subset (mem_union_right _ ha) (singleton_subset_iff.mpr hz))⟩))

end Local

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

namespace Local
variable {z : ZMod N}

theorem safe (hx : x ∈ available s) (h : ¬exception s x) : SafeRows s {x} := by
  have hm : x ≠ -x := fun he => h (Or.inl he)
  have hp : -x ∉ present s := fun he => h (Or.inr (Or.inl
    ⟨hm,insert_subset he (singleton_subset_iff.mpr (mem_union_right _ hx))⟩))
  have ht : clean s x := ⟨hm,fun he => hp (mem_union_left _ he),fun he => hp (mem_union_right _ he)⟩
  have hf : ∀ y ∈ available s, x ≠ y → x+x ≠ y ∧ y+y ≠ x := by
    intro y hy hn
    refine ⟨fun he => h (close ht hx (mem_union_right _ hy) hn
      (mem_union_right _ (mem_union_left _ (mem_singleton.mpr he.symm)))),
      fun he => h (close ht hx (mem_union_right _ hy) hn
        (mem_union_right _ (mem_union_right _ (mem_union_left _
          (mem_filter.mpr ⟨mem_univ _,he⟩)))))⟩
  have hg : ∀ y ∈ available s, ∀ a ∈ s, (a,y) ∈ link x → clean s y ∧ clean s a := by
    intro y hy a ha he
    obtain ⟨_,hay,_,_,hax,hyx,hh⟩ := mem_filter.mp he
    change a+y=x ∨ a+x=y ∨ y+x=a at hh
    have h₁ : Triple x y a := by unfold Triple;rw [add_comm x y,add_comm x a,add_comm y a];tauto
    have h₂ : Triple x a y := by unfold Triple;rw [add_comm x a,add_comm x y];tauto
    exact ⟨by by_contra hn;exact h (triple ht hx (mem_union_right _ hy) (mem_union_left _ ha)
      (Ne.symm hyx) (Ne.symm hax) (Ne.symm hay) h₁ hn),
      by by_contra hn;exact h (triple ht hx (mem_union_left _ ha) (mem_union_right _ hy)
        (Ne.symm hax) (Ne.symm hyx) hay h₂ hn)⟩
  intro v hv
  obtain rfl := mem_singleton.mp hv
  refine ⟨ht,?_,fun y hy hn _ => ⟨(hf y hy hn).1,(hf y hy hn).2,fun a ha he => (hg y hy a ha he).2⟩⟩
  intro B hb w hw
  rcases hb with ⟨y,hy,hn,hc,rfl⟩|⟨y,hy,z,hz,hxy,hxz,hyz,hc,rfl⟩
  · obtain rfl := mem_singleton.mp hw
    rcases (link_conflict hx hy hn).mp hc with ⟨a,ha,he⟩|he|he
    · exact (hg _ hy _ ha he).1
    · exact False.elim ((hf _ hy hn).1 he)
    exact False.elim ((hf _ hy hn).2 he)
  by_contra hn
  apply h
  rcases mem_insert.mp hw with rfl|hw
  · exact triple ht hx (mem_union_right _ hy) (mem_union_right _ hz) hxy hxz hyz hc hn
  obtain rfl := mem_singleton.mp hw
  refine triple ht hx (mem_union_right _ hz) (mem_union_right _ hy) hxz hxy (Ne.symm hyz) ?_ hn
  unfold Triple at *
  rw [add_comm w y]
  tauto

end Local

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

namespace Local
variable {τ err : ℕ → ℝ} {Nlog δ jump : ℝ} {h : ℕ} {z : ZMod N}


def mass (G : ℕ → Finset (ZMod N) → Prop) (j : ℕ) (U : Finset (ZMod N)) :=
  restricted G (fun s => mark (U ⊆ present s)) j 0 ∅

structure Small (G : ℕ → Finset (ZMod N) → Prop) (j : ℕ) (t ε : ℝ) : Prop where
  cost : ∀ U : Finset (ZMod N), U.card ≤ 4 → ∀ c : ℝ, c ≤ coeff U ∅ →
    mass G j U ≤ 256 * exp (ε - c*t)

theorem coverage (hG : OrbitGuard G τ err Nlog δ jump h j) (hh : 8 ≤ h)
    (ht : 0 ≤ τ j) (hp : j*exp (-Nlog + δ + 3*h*jump + 3*τ j) ≤ 1) :
    Small G j (τ j) (∑ i ∈ range j, err i) := by
  let ν := -Nlog + δ + 3*h*jump
  let ε := ∑ i ∈ range j, err i
  constructor
  intro U hu c hc
  let f := fun X : Finset (ZMod N) => indicator (fun t => X ⊆ t ∧ U \ X ⊆ available t)
  have hm : ∀ s, mark (U ⊆ present s) ≤ ∑ X ∈ U.powerset, f X s := by
    intro s
    have hn : ∀ X ∈ U.powerset, 0 ≤ f X s := by
      intro _ _
      unfold f indicator
      split <;> norm_num
    by_cases he : U ⊆ present s
    · have hi : U ∩ s ⊆ s ∧ U \ (U ∩ s) ⊆ available s := by
        refine ⟨inter_subset_right,?_⟩
        intro x hx
        obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
        exact (mem_union.mp (he hx)).resolve_left (fun hs => hn (mem_inter.mpr ⟨hx,hs⟩))
      exact le_trans (by simp only [f,indicator,hi,mark,he,and_self,↓reduceIte,le_refl])
        (single_le_sum hn (mem_powerset.mpr (inter_subset_left (s₂ := s))))
    simpa [mark,he] using sum_nonneg hn
  unfold mass
  apply (restricted_mono G hm j 0 ∅).trans
  rw [restricted_sum G U.powerset f]
  have bound : ∀ X ∈ U.powerset, restricted G (f X) j 0 ∅ ≤ 16 * exp (ε - c*τ j) := by
    intro X hX
    have hx := mem_powerset.mp hX
    have he : X ∪ (U \ X) = U := by ext a;have ha : a ∈ X → a ∈ U := fun h => hx h;simp;tauto
    have hf := hG.probability X (U \ X) (by rw [he]; omega)
    dsimp only at hf
    rw [he] at hf
    apply hf.trans
    have hr : (missing U).card ≤ 4 :=
      (card_le_card sdiff_subset).trans (card_image_le.trans hu)
    have hs : 1 + j*exp (ν+2*τ j) ≤ 2 := by
      have hle : j*exp (ν+2*τ j) ≤ 1 := (mul_le_mul_of_nonneg_left
        (exp_le_exp.mpr (show ν+2*τ j ≤ ν+3*τ j by linarith)) (Nat.cast_nonneg j)).trans hp
      linarith
    have ht' : orbitCoeff X (U \ X) ∅ = coeff U ∅ := by
      simp [orbitCoeff,pending,he,coeff]
    have ha : table X (U \ X) j (τ j) ν ε =
        exp (ε - coeff U ∅*τ j)*(j*exp (ν+3*τ j))^X.card := by
      unfold table
      rw [ht',mul_pow,← exp_natCast_mul,mul_left_comm,← exp_add]
      congr 2
      ring
    change table X _ j (τ j) ν ε * (1 + j*exp (ν+2*τ j))^_ ≤ _
    rw [ha,mul_comm (16:ℝ)]
    apply mul_le_mul _ _ (by positivity) (by positivity)
    · exact (mul_le_of_le_one_right (by positivity)
        (pow_le_one₀ (by positivity) hp)).trans (exp_le_exp.mpr
          (sub_le_sub_left (mul_le_mul_of_nonneg_right hc ht) _))
    exact (pow_le_pow_left₀ (by positivity) hs _).trans
      ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hr).trans (by norm_num))
  apply (sum_le_sum bound).trans
  rw [sum_const,nsmul_eq_mul,card_powerset]
  have hc' : ((2^U.card:ℕ):ℝ) ≤ 16 := by
    exact_mod_cast (pow_le_pow_right₀ (by decide : (1:ℕ) ≤ 2) hu)
  change _ ≤ 256*exp (ε - c * τ j)
  nlinarith [mul_le_mul_of_nonneg_right hc' (exp_pos (ε-c*τ j)).le]
end Local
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

namespace Local
variable {τ err : ℕ → ℝ} {Nlog δ jump : ℝ} {h : ℕ} {z : ZMod N}

def pair (x : ZMod N) (s : Finset (ZMod N)) :=
  mark (x ≠ -x ∧ {-x,x} ⊆ present s)
def closeCount (x : ZMod N) (s : Finset (ZMod N)) :=
  ∑ y ∈ hazardSet x, mark ({x,y} ⊆ present s)
def tripleCount (x : ZMod N) (s : Finset (ZMod N)) :=
  ∑ y, ∑ z ∈ choices x y, mark (({-y,y} ∪ {x,z}) ⊆ present s)

theorem pos (A : Prop) : 0 ≤ mark A := by unfold mark;split <;> norm_num

theorem row_charge (s : Finset (ZMod N)) : badRows s ≤
    2 + ∑ x, (pair x s + closeCount x s + tripleCount x s) := by
  have hh : ∀ x, 0 ≤ pair x s ∧ 0 ≤ closeCount x s ∧ 0 ≤ tripleCount x s :=
    fun x => ⟨pos _,sum_nonneg (fun _ _ => pos _),
      sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => pos _))⟩
  have he : ∀ x ∈ available s, bad s x ≤ mark (x = -x) +
      (pair x s + closeCount x s + tripleCount x s) := by
    intro x hx
    obtain ⟨hp,hc,ht⟩ := hh x
    have hm := pos (x = -x)
    by_cases ha : SafeRows s {x}
    · simp only [bad,mark,ha,not_true_eq_false,↓reduceIte]
      unfold mark at hm
      linarith
    have hn : exception s x := by by_contra h;exact ha (safe hx h)
    have hb : bad s x = 1 := by simp [bad,mark,ha]
    rw [hb]
    rcases hn with hf|hp'|⟨y,hy,hn⟩|⟨y,z,hz,hn⟩
    · have hf' : mark (x = -x) = 1 := by unfold mark;split <;> tauto
      linarith
    · have hf' : pair x s = 1 := by unfold pair mark;split <;> tauto
      linarith
    · have hf' : 1 ≤ closeCount x s := by
        unfold closeCount
        apply le_trans _ (single_le_sum (fun _ _ => pos _) hy)
        simp [mark,hn]
      linarith
    have hf' : 1 ≤ tripleCount x s := by
      unfold tripleCount
      apply le_trans _ (single_le_sum (fun _ _ => sum_nonneg (fun _ _ => pos _)) (mem_univ y))
      apply le_trans _ (single_le_sum (fun _ _ => pos _) hz)
      simp only [mark,hn,↓reduceIte,le_refl]
    linarith
  apply (sum_le_sum he).trans
  apply (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ =>
    add_nonneg (pos _) (add_nonneg (add_nonneg (hh x).1 (hh x).2.1) (hh x).2.2))).trans
  rw [sum_add_distrib]
  apply add_le_add_left
  have heq : ∑ x : ZMod N, mark (x = -x) = ∑ _ ∈ fixed N, (1:ℝ) := by
    rw [fixed,sum_filter];apply sum_congr rfl;intro x _;unfold mark;split_ifs <;> rfl
  rw [heq,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast fixed_card N

end Local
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


namespace Local
variable {τ err : ℕ → ℝ} {Nlog δ jump : ℝ} {h : ℕ} {z : ZMod N}

open Auxiliary.Witness

variable {t ε : ℝ}

theorem Small.pairs (H : Small G j t ε) (x : ZMod N) :
    restricted G (pair x) j 0 ∅ ≤ 256*exp (ε-4*t) := by
  by_cases hx : x = -x
  · apply le_trans (restricted_le G _ (fun _ => (0:ℝ)) (fun _ => le_rfl) j 0
      (fun s _ => by unfold pair mark;split <;> tauto) _)
    rw [run_const]
    positivity
  unfold pair
  simpa [mass,hx] using H.cost {-x,x} ((card_insert_le _ _).trans (by simp))
    4 (antipodal hx).ge

theorem Small.neighbours (H : Small G j t ε) (x : ZMod N) :
    restricted G (closeCount x) j 0 ∅ ≤ 7*(256*exp (ε-5*t)) := by
  unfold closeCount
  rw [restricted_sum G _ (fun y s => mark ({x,y} ⊆ present s))]
  apply le_trans (sum_le_sum (g := fun _ => 256*exp (ε-5*t)) ?_)
  · rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast near_card x) (by positivity)
  intro y hy
  obtain ⟨hx,h1,h2⟩ := (mem_filter.mp hy).2
  apply H.cost {x,y} ((card_insert_le _ _).trans (by simp))
  have he : coeff ({x} ∪ {y} : Finset (ZMod N)) ∅ =
      coeff ({x} : Finset (ZMod N)) ∅ + coeff ({y} : Finset (ZMod N)) ∅ := by
    apply coeff_union
    simpa using And.intro (Ne.symm h1) (Ne.symm h2)
  rw [singleton_union,single hx] at he
  rw [he]
  simp only [coeff,sum_singleton,orbitWeight]
  split_ifs <;> first | norm_num;done | simp_all

theorem Small.triples (H : Small G j t ε) (x : ZMod N) :
    restricted G (tripleCount x) j 0 ∅ ≤ N*(3*(256*exp (ε-10*t))) := by
  unfold tripleCount
  rw [restricted_sum G _ (fun y s => ∑ z ∈ choices x y, mark (({-y,y} ∪ {x,z}) ⊆ present s))]
  apply le_trans (sum_le_sum (g := fun _ => 3*(256*exp (ε-10*t))) ?_)
  · simp [ZMod.card]
  intro y _
  rw [restricted_sum G _ (fun z s => mark (({-y,y} ∪ {x,z}) ⊆ present s))]
  apply le_trans (sum_le_sum (g := fun _ => 256*exp (ε-10*t)) ?_)
  · rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast options_card x y) (by positivity)
  intro z hz
  obtain ⟨hx,hy,hz,h1,h2,h3,h4,h5,h6⟩ := (mem_filter.mp hz).2
  apply H.cost ({-y,y} ∪ {x,z}) ((card_union_le _ _).trans
    (Nat.add_le_add ((card_insert_le _ _).trans (by simp : _ ≤ 2))
      ((card_insert_le _ _).trans (by simp : _ ≤ 2))))
  rw [coeff_union,antipodal hy,← singleton_union,coeff_union,single hx,single hz]
  · norm_num
  · simpa using And.intro (Ne.symm h3) (Ne.symm h4)
  have hn : -y ≠ x := fun h => h2 (by rw [← h,neg_neg])
  simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq,neg_neg]
  tauto

end Local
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


namespace Local
variable {τ err : ℕ → ℝ} {Nlog δ jump : ℝ} {h : ℕ} {z : ZMod N}


theorem add (G : ℕ → Finset (ZMod N) → Prop) (f g : Finset (ZMod N) → ℝ) :
    restricted G (fun s => f s + g s) j 0 ∅ =
      restricted G f j 0 ∅ + restricted G g j 0 ∅ := by
  simpa only [one_mul] using restricted_linear G f g 1 j 0 ∅

def price (N : ℕ) (t ε : ℝ) :=
  2 + N * (256*exp (ε-4*t) + 7*(256*exp (ε-5*t)) + N*(3*(256*exp (ε-10*t))))

theorem Small.row_estimate {t ε : ℝ} (H : Small G j t ε) :
    restricted G badRows j 0 ∅ ≤ price N t ε := by
  apply (restricted_mono G row_charge j 0 ∅).trans
  rw [add G (fun _ => 2) (fun s => ∑ x, (pair x s + closeCount x s + tripleCount x s)),
    restricted_sum G _ (fun x s => pair x s + closeCount x s + tripleCount x s)]
  unfold price
  apply add_le_add
  · exact (restricted_le G _ (fun _ => 2) (by intros;norm_num) j 0
      (fun _ _ => le_rfl) ∅).trans (run_const _ _ _).le
  apply le_trans (sum_le_sum (g := fun _ => 256*exp (ε-4*t) +
    7*(256*exp (ε-5*t)) + N*(3*(256*exp (ε-10*t)))) ?_)
  · simp [ZMod.card,mul_add]
  intro x _
  rw [add G (fun s => pair x s + closeCount x s) (tripleCount x),
    add G (pair x) (closeCount x)]
  exact add_le_add (add_le_add (H.pairs x) (H.neighbours x)) (H.triples x)

end Local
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


open Auxiliary Witness
variable {w : ℕ} {δ p z price : ℝ} {U : Config}


def rate (d A : ℝ) (k : ℕ) := (1+A)*d^6 + collisionFactor d A k

theorem certified_mask (S : FinalScale N j w m k U p d b δ C price z) (hs : U.guarded N j s) :
    residual s d C (S.power+1) m k ≤
      (1+(S.power+1:ℝ))*badRows s + rate d (S.power+1) k * returns s d C m (lengthCap k) := by
  let F := S.F.host hs.1 hs.2.1
  have hd := F.positive
  have he : 0 ≤ S.F.E := by
    obtain ⟨v,hv⟩ := F.nonempty
    exact (Nat.cast_nonneg _).trans (F.degrees v hv).1
  have ht := S.F.cap
  have hβ := beta_nonneg hd m
  have hu : 8*C^2*(S.F.E+S.F.D*beta d m) ≤ ((S.power:ℝ)+1)*d :=
    by simpa only [← S.cost] using S.width
  have ha : rowCap d C S.F.E S.F.D m ≤ ((S.power:ℝ)+1) := by
    unfold rowCap
    rw [show 2*C^2*(S.F.E/d)+4*C^2/d*beta d m*S.F.D =
      (2*C^2*S.F.E+4*C^2*(S.F.D*beta d m))/d by ring]
    rw [div_le_iff₀ hd]
    nlinarith [show 0 ≤ C^2*S.F.E by positivity,show 0 ≤ C^2*(S.F.D*beta d m) by positivity]
  have hr : 0 ≤ S.F.rad := by
    have := S.F.error
    have := S.F.horizon
    unfold EndScale.rad
    positivity
  have hc : 1 ≤ C := by
    have h1 : 1 ≤ exp (2+S.F.rad) := one_le_exp (by linarith)
    linarith [S.cost]
  have h1 := S.horizon

  let A : ℝ := S.power+1
  have ha' : 0 ≤ A := by unfold A;positivity
  have hl := mask_bound (d := d) (m := m)
    (by linarith [log_le_sub_one_of_pos (by positivity : 0 < 1+d)])
    (by linarith) hc (s := s)
    (fun x hx => ⟨(F.degrees x hx).1,(F.degrees x hx).2.1⟩) ha ha'
  have h2 := returns_mono (s := s) (m := m) (C := C) hd
    (show 3 ≤ lengthCap k by unfold lengthCap;omega)
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (1+A)*d^6)
  unfold residual rate
  unfold A at h3
  linarith

def anomalyPrice (N j : ℕ) (U : Config) :=
  Local.price N (time N j) (j*orbitError N j 8 U.B U.a (overlap U.h U.R))

def affordable (N j : ℕ) (U : Config) :=
  j * exp (-log N + U.a + 3*(8:ℕ)*((j:ℝ)/N) + 3*time N j) ≤ 1

omit [NeZero m] in
theorem anomaly (S : FinalScale N j w m k U p d b δ C price z) (hf : affordable N j U) :
    restricted (U.guarded N) badRows j 0 ∅ ≤ anomalyPrice N j U := by
  have H := guarded_status (B := U.B) (h := U.h) (R := U.R) (I := U.I) (o := U.o)
    S.nonneg S.F.box.alive
  have H' : Local.Small (U.guarded N) j (time N j)
      (∑ _i ∈ range j, orbitError N j 8 U.B U.a (overlap U.h U.R)) :=
    Local.coverage (H.guard le_rfl 8) le_rfl (by unfold time;positivity) hf
  simpa only [anomalyPrice,sum_const,card_range,nsmul_eq_mul] using H'.row_estimate

def bill (N j : ℕ) [NeZero N] (U : Config) (d C A : ℝ) (m k : ℕ) :=
  (1+A)*anomalyPrice N j U + rate d A k *
    restricted (U.guarded N) (fun s => returns s d C m (lengthCap k)) j 0 ∅

theorem budget (S : FinalScale N j w m k U p d b δ C price z) (hf : affordable N j U)
    (h : multiplier d (S.power+1) (minimum N j U.a) k *
      bill N j U d C (S.power+1) m k ≤ 1/(16*d)) :
    multiplier d (S.power+1) (minimum N j U.a) k *
      restricted (U.guarded N) (fun s => residual s d C (S.power+1) m k) j 0 ∅ ≤ 1/(16*d) := by
  have hd := S.F.box.positive
  apply le_trans _ h
  apply mul_le_mul_of_nonneg_left _ (by unfold multiplier minimum;positivity)
  let A : ℝ := S.power+1
  let f := fun s : Finset (ZMod N) => returns s d C m (lengthCap k)
  calc
    _ ≤ restricted (U.guarded N) (fun s => (1+A)*badRows s + rate d A k*f s) j 0 ∅ := by
      apply restricted_last
      intro t ht
      rw [zero_add] at ht
      exact certified_mask S ht
    _ ≤ _ := by
      rw [restricted_linear _ (fun s => (1+A)*badRows s) f,restricted_scale _ badRows]
      exact add_le_add (mul_le_mul_of_nonneg_left (anomaly S hf) (by unfold A;positivity)) le_rfl

end Walk
end
end Response.SumFree

namespace Response.SumFree
open Finset Protected Filter Paths Auxiliary.Witness
noncomputable section

theorem bennett_of_returns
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
    (hfinal : ∀ᶠ k in atTop, ∃ S : FinalScale (2*(k+1)) (cutoff r k)
      (w k) (M k) (depth k) (U k) (p k) (d k) (b k) (δ k) (C k) (price k) (z k),
      Walk.affordable (2*(k+1)) (cutoff r k) (U k) ∧
      Transport.multiplier (d k) (S.power+1)
        (Auxiliary.minimum (2*(k+1)) (cutoff r k) (U k).a) (depth k) *
      Walk.bill (2*(k+1)) (cutoff r k) (U k) (d k) (C k) (S.power+1) (M k) (depth k) ≤ 1/(16*d k)) :
    Bennett := by
  refine bennett_of_walks r p d U depth M C b δ w z hz price hprice hr hsmall hscale
    hsize hchain ?_
  filter_upwards [hfinal,hsize] with k hk hm
  obtain ⟨S,hs⟩ := hk
  have ha : 0 < (M k:ℝ) := lt_of_lt_of_le (by positivity) hm
  have : NeZero (M k) := ⟨(Nat.cast_pos.mp ha).ne'⟩
  exact ⟨S,Walk.budget S hs.1 hs.2⟩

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


structure Dart (N : ℕ) where
  src : ZMod N
  bag : Finset (ZMod N)
  dst : ZMod N
instance : Fintype (Dart N) :=
  Fintype.ofEquiv (ZMod N × Finset (ZMod N) × ZMod N)
    ⟨fun p => ⟨p.1,p.2.1,p.2.2⟩,fun a => (a.src,a.bag,a.dst),fun _ => rfl,fun _ => rfl⟩

variable {a b c : Dart N} {u v l : List (Dart N)}

def valid (s : Finset (ZMod N)) (a : Dart N) :=
  a.src ∈ ordinarySet s ∧ a.dst ∈ ordinarySet s ∧ a.bag ∈ through s a.src a.dst

def joins (a b : Dart N) := a.dst = b.src ∧ a.bag ≠ b.bag

def legal (s : Finset (ZMod N)) : List (Dart N) → Prop
  | [] => True
  | a :: u => valid s a ∧ (∀ b ∈ u.head?, joins a b) ∧ legal s u

def weight (d C : ℝ) (m : ℕ) (u : List (Dart N)) :=
  (u.map fun a => Walk.mass d C m a.bag).prod

def labels (u : List (Dart N)) := u.toFinset.biUnion Dart.bag

def size (u : List (Dart N)) := (u.map fun a => a.bag.card - 1).sum

def safe (s : Finset (ZMod N)) (u : List (Dart N)) :=
  ∀ a ∈ u, SafeRows s {a.src} ∧ SafeRows s {a.dst}

def badPath (s : Finset (ZMod N)) (u : List (Dart N)) :=
  ¬safe s u ∨ (labels u).card ≤ size u

def words (N : ℕ) [NeZero N] : ℕ → Finset (List (Dart N))
  | 0 => {[]}
  | n+1 => (univ ×ˢ words N n).image (fun p => p.1 :: p.2)

def paths (s : Finset (ZMod N)) (n : ℕ) := (words N n).filter (legal s)
def failures (s : Finset (ZMod N)) (n : ℕ) := (paths s n).filter (badPath s)
def cost (s : Finset (ZMod N)) (n : ℕ) (d C : ℝ) (m : ℕ) :=
  ∑ u ∈ failures s n, weight d C m u

theorem valid.ends (h : valid s a) : a.src ∈ a.bag ∧ a.dst ∈ a.bag ∧ a.src ≠ a.dst := by
  obtain ⟨_,hn,hh⟩ := mem_filter.mp h.2.2
  rcases hh with ⟨_,h⟩|⟨z,_,h⟩ <;> simp [h,hn]

theorem valid.size (h : valid s a) : 2 ≤ a.bag.card ∧ a.bag.card ≤ 3 := by
  obtain ⟨_,hn,hh⟩ := mem_filter.mp h.2.2
  rcases hh with ⟨_,h⟩|⟨z,hz,h⟩
  · simp [h,hn]
  obtain ⟨_,_,h1,h2,_⟩ := mem_filter.mp hz
  simp [h,hn,h1,h2]

theorem legal.member (h : legal s u) (ha : a ∈ u) : valid s a := by
  induction u with
  | nil => simp at ha
  | cons b u ih =>
    rw [legal] at h
    rcases List.mem_cons.mp ha with rfl|ha
    · exact h.1
    exact ih h.2.2 ha

theorem mem_words : u ∈ words N n ↔ u.length = n := by
  induction n generalizing u with
  | zero => simp [words]
  | succ n ih =>
    cases u <;> simp [words,ih]

theorem mem_paths : u ∈ paths s n ↔ u.length = n ∧ legal s u := by
  simp only [paths,mem_filter,mem_words]

theorem mem_failures : u ∈ failures s n ↔ u.length = n ∧ legal s u ∧ badPath s u := by
  simp only [failures,mem_filter,mem_paths,and_assoc]

omit [NeZero m] [NeZero N] in
theorem weight_nonneg (hd : 0 < d) (u : List (Dart N)) : 0 ≤ weight d C m u :=
  List.prod_nonneg fun _ h => by
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
    exact mass_pos hd _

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


def darts (s : Finset (ZMod N)) := univ.filter (valid s)

theorem expand (f : Dart N → ℝ) :
    ∑ a ∈ darts s, f a = foldArc s (fun x F y => f ⟨x,F,y⟩) := by
  let A := (ordinarySet s).sigma (fun x => (ordinarySet s).sigma (through s x))
  let g := fun a : Dart N => (⟨a.src,⟨a.dst,a.bag⟩⟩ :
    Σ _ : ZMod N, Σ _ : ZMod N, Finset (ZMod N))
  have he : (darts s).image g = A := by
    ext ⟨x,y,F⟩
    simp only [mem_image,darts,mem_filter,mem_univ,true_and,A,mem_sigma]
    constructor
    · rintro ⟨⟨u,H,v⟩,h,heq⟩
      cases heq
      exact h
    exact fun h => ⟨⟨x,F,y⟩,h,rfl⟩
  have hi : Function.Injective g :=
    Function.LeftInverse.injective (g := fun p => ⟨p.1,p.2.2,p.2.1⟩) (fun _ => rfl)
  have hh := sum_image (f := fun p => f ⟨p.1,p.2.2,p.2.1⟩) (s := darts s) hi.injOn
  rw [he] at hh
  simpa only [A,sum_sigma,foldArc,g] using hh.symm

structure Bound (s : Finset (ZMod N)) (d C A : ℝ) (m : ℕ) : Prop where
  pos : 0 < d
  cap : ∀ x ∈ ordinarySet s, ∑ y ∈ ordinarySet s, ∑ F ∈ through s x y, Walk.mass d C m F ≤ A

theorem bounded (hd : 0 < d) (hh : ∀ x ∈ ordinarySet s, graphDegree s x ≤ E ∧ 2*tripleDegree s x ≤ D)
    (ha : rowCap d C E D m ≤ A) : Bound s d C A m := by
  refine ⟨hd,fun x hx => ?_⟩
  have he := through_weight (d := d) (C := C) (m := m) hx (fun _ _ => (1:ℝ))
  rw [Transport.identity hx (fun _ => (1:ℝ))] at he
  simp only [mul_one] at he
  rw [he]
  exact (row_bound hd hx (hh x hx).1 (hh x hx).2).trans ha

omit [NeZero m] in
theorem Bound.src (H : Bound s d C A m) (hx : x ∈ ordinarySet s) :
    ∑ a ∈ (darts s).filter (fun a => a.src = x), Walk.mass d C m a.bag ≤ A := by
  rw [sum_filter,expand,foldArc]
  rw [sum_eq_single_of_mem x hx]
  · simp only [↓reduceIte];exact H.cap x hx
  intro u _ hn
  simp [hn]


omit [NeZero m] in
theorem Bound.dst (H : Bound s d C A m) (hx : x ∈ ordinarySet s) :
    ∑ a ∈ (darts s).filter (fun a => a.dst = x), Walk.mass d C m a.bag ≤ A := by
  rw [sum_filter,expand,← reverse,foldArc]
  rw [sum_eq_single_of_mem x hx]
  · simp only [↓reduceIte];exact H.cap x hx
  intro u _ hn
  simp [hn]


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


theorem legal.suffix (hl : legal s (u ++ v)) : legal s v := by
  induction u with
  | nil => exact hl
  | cons a u ih => rw [List.cons_append,legal] at hl;exact ih hl.2.2

theorem legal.prefix (hl : legal s (u ++ v)) : legal s u := by
  induction u with
  | nil => trivial
  | cons a u ih =>
    rw [List.cons_append,legal] at hl
    rw [legal]
    refine ⟨hl.1,?_,ih hl.2.2⟩
    cases u
    · simp
    exact hl.2.1

theorem legal.middle (h : legal s (u ++ a :: b :: v)) : joins a b := by
  have ht := h.suffix
  rw [legal] at ht
  exact ht.2.1 b rfl

omit [NeZero N] in
theorem labels_append : labels (u ++ v) = labels u ∪ labels v := by
  simp [labels,union_biUnion]

omit [NeZero N] in
theorem labels_cons : labels (a :: u) = a.bag ∪ labels u := by
  simp [labels]

omit [NeZero N] in
theorem labels_snoc : labels (u ++ [a]) = labels u ∪ a.bag := by
  rw [labels_append];simp [labels]

omit [NeZero N] in
theorem size_append : size (u ++ v) = size u + size v := by
  simp [size]

omit [NeZero N] in
theorem size_cons : size (a :: u) = a.bag.card-1 + size u := by
  simp [size]

omit [NeZero N] [NeZero m] in
theorem weight_cons : weight d C m (a :: u) = Walk.mass d C m a.bag * weight d C m u := by
  simp [weight]

omit [NeZero N] [NeZero m] in
theorem weight_snoc : weight d C m (u ++ [a]) = Walk.mass d C m a.bag * weight d C m u := by
  simp [weight,mul_comm]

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


def occurs (s : Finset (ZMod N)) (y : ZMod N) (Q : Finset (ZMod N)) :
    List (Dart N) → ZMod N → Finset (ZMod N) → Prop
  | [], x, P => x = y ∧ P ≠ Q
  | a :: u, x, P => valid s a ∧ x = a.src ∧ P ≠ a.bag ∧ occurs s y Q u a.dst a.bag

theorem occurs.legal_path (h : occurs s y Q u x P) : legal s u := by
  induction u generalizing x P with
  | nil => trivial
  | cons a u ih =>
    rw [occurs] at h
    rw [legal]
    refine ⟨h.1,?_,ih h.2.2.2⟩
    intro b hb
    cases u with
    | nil => simp at hb
    | cons b' u =>
      have hh := h.2.2.2
      rw [occurs] at hh
      obtain rfl : b' = b := by simpa using hb
      exact ⟨hh.2.1,hh.2.2.1⟩

theorem occurs.ends (h : occurs s y Q u x P) (hn : u ≠ []) :
    x ∈ labels u ∧ y ∈ labels u ∧ (labels u).card ≤ size u + 1 := by
  induction u generalizing x P with
  | nil => contradiction
  | cons a u ih =>
    rw [occurs] at h
    obtain ⟨ha,rfl,_,ht⟩ := h
    rw [labels_cons,size_cons]
    refine ⟨mem_union_left _ ha.ends.1,?_⟩
    by_cases hu : u = []
    · subst u
      rw [occurs] at ht
      obtain ⟨rfl,_⟩ := ht
      refine ⟨mem_union_left _ ha.ends.2.1,?_⟩
      have := ha.size
      simp [labels,size]
      omega
    obtain ⟨hx,hy,hh⟩ := ih ht hu
    have hi : 0 < (a.bag ∩ labels u).card := card_pos.mpr ⟨_,mem_inter.mpr ⟨ha.ends.2.1,hx⟩⟩
    have := card_union_add_card_inter a.bag (labels u)
    exact ⟨mem_union_right _ hy,by omega⟩

theorem occurs.closed (h : occurs s x Q u x P) (hn : u ≠ []) : badPath s u := by
  right
  cases u with
  | nil => contradiction
  | cons a u =>
    rw [occurs] at h
    obtain ⟨ha,rfl,_,ht⟩ := h
    have hu : u ≠ [] := by
      rintro rfl
      rw [occurs] at ht
      exact ha.ends.2.2 ht.1.symm
    obtain ⟨hx,hy,hh⟩ := ht.ends hu
    have hi : 2 ≤ (a.bag ∩ labels u).card := by
      have H : ({a.src,a.dst} : Finset _) ⊆ a.bag ∩ labels u :=
        insert_subset (mem_inter.mpr ⟨ha.ends.1,hy⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨ha.ends.2.1,hx⟩))
      simpa [ha.ends.2.2] using card_le_card H
    rw [labels_cons,size_cons]
    have := card_union_add_card_inter a.bag (labels u)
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


theorem partition (s : Finset (ZMod N)) (n : ℕ) (f : List (Dart N) → ℝ)
    (hz : ∀ a : Dart N, ¬valid s a → ∀ u, f (a::u) = 0) :
    ∑ u ∈ words N (n+1), f u = ∑ a ∈ darts s, ∑ u ∈ words N n, f (a::u) := by
  rw [words,sum_image]
  · rw [sum_product]
    apply Eq.symm
    apply sum_subset (subset_univ _)
    intro a _ ha
    exact sum_eq_zero (fun u _ => hz a (fun h => ha (mem_filter.mpr ⟨mem_univ _,h⟩)) u)
  intro ⟨a,u⟩ _ ⟨b,v⟩ _ h
  simpa using h

omit [NeZero m] in
theorem kernel_eq (n : ℕ) (x : ZMod N) (P : Finset (ZMod N)) :
    kernel s d C m n x P y Q =
      ∑ u ∈ words N n, if occurs s y Q u x P then weight d C m u else 0 := by
  induction n generalizing x P with
  | zero => simp [kernel,words,occurs,weight]
  | succ n ih =>
    rw [kernel,partition s _ (fun u => if occurs s y Q u x P then weight d C m u else 0)
      (by intro a ha u;simp [occurs,ha]),expand,foldArc,foldArc]
    apply sum_congr rfl
    intro v hv
    apply sum_congr rfl
    intro w hw
    apply sum_congr rfl
    intro F hF
    have ha : valid s ⟨v,F,w⟩ := ⟨hv,hw,hF⟩

    rw [ih,mul_sum]
    apply sum_congr rfl
    intro u _
    simp only [occurs,ha,true_and,weight_cons]
    by_cases h₁ : x = v <;> by_cases h₂ : P ≠ F <;> simp [h₁,h₂,mul_ite]

end Arc

end Walk
end
end Response.SumFree
