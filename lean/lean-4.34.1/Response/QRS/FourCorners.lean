module

public import Mathlib.GroupTheory.FreeAbelianGroup
public import Mathlib.GroupTheory.QuotientGroup.Basic
@[expose] public section

/-!
# A four-corner equation yields a complete additive encoding

Finite-table part of FOUR-CORNERS, independent of the probabilistic limit theorems.
The relation at the origin fixes the additive constant. The other generators
identify the two changes of a column at arbitrary rows. Pair transport only
needs to match unordered pairs. No algorithm for enumerating tables is assumed.
-/

namespace Response.QRS.Corner

open FreeAddCommGroup

variable {A H : Type*} [AddCommGroup H]

/-- A collection of projected two-slot responses. -/
abbrev Tables (A : Type*) := (A → A → A) → Prop

/-- The four-corner test, in difference form. -/
def Law (P : Tables A) (f : A → H) : Prop :=
  ∀ T, P T → ∀ x x' y y', f (T x y) - f (T x y') = f (T x' y) - f (T x' y')

def Latin (T : A → A → A) : Prop :=
  (∀ x, Function.Bijective (T x)) ∧ (∀ y, Function.Bijective (fun x => T x y))

def Preserves (P : Tables A) (g : A → A) : Prop :=
  ∀ T, P T → P (fun x y => g (T x y))

def MovesPairs (P : Tables A) : Prop :=
  ∀ x y, x ≠ y → ∀ a b, a ≠ b → ∃ g : A → A, Preserves P g ∧
      ((g x = a ∧ g y = b) ∨ (g x = b ∧ g y = a))

/-- Free differences modulo the common four-corner relations. -/
def relations (P : Tables A) (o : A) : AddSubgroup (FreeAddCommGroup A) :=
  AddSubgroup.closure {w | w = of o ∨
    ∃ T, P T ∧ ∃ x x' y y', w =
      (of (T x y) - of (T x y')) - (of (T x' y) - of (T x' y'))}

abbrev Space (P : Tables A) (o : A) := FreeAddCommGroup A ⧸ relations P o

def encode (P : Tables A) (o : A) (x : A) : Space P o :=
  QuotientAddGroup.mk' (relations P o) (of x)

variable {P : Tables A} {o : A} {f : A → H}

@[simp] theorem encode_origin (P : Tables A) (o : A) : encode P o o = 0 := by
  apply (QuotientAddGroup.eq_zero_iff (N := relations P o) (of o)).mpr
  exact AddSubgroup.subset_closure (Or.inl rfl)

theorem encode_law (P : Tables A) (o : A) : Law P (encode P o) := by
  intro T hT x x' y y'
  apply sub_eq_zero.mp
  unfold encode
  rw [← map_sub, ← map_sub, ← map_sub]
  apply (QuotientAddGroup.eq_zero_iff (N := relations P o) _).mpr
  exact AddSubgroup.subset_closure (Or.inr ⟨T, hT, x, x', y, y', rfl⟩)

/-- Every solution factors through the common group of differences. -/
theorem factor (o : A) (hf : Law P f) :
    ∃ L : Space P o →+ H, ∀ x, L (encode P o x) = f x - f o := by
  let g := fun x => f x - f o
  have hker : relations P o ≤ (lift g).ker := by
    apply (AddSubgroup.closure_le _).mpr
    intro w hw
    apply AddMonoidHom.mem_ker.mpr
    rcases hw with h | ⟨T, hT, x, x', y, y', h⟩
    · rw [h, lift_apply_of, show g o = 0 from sub_self _]
    · rw [h, map_sub, map_sub, map_sub]
      simp only [lift_apply_of, g, sub_sub_sub_cancel_right, hf T hT x x' y y', sub_self]
  refine ⟨QuotientAddGroup.lift (relations P o) (lift g) hker, ?_⟩
  intro x
  exact (QuotientAddGroup.lift_mk' (relations P o) hker (of x)).trans
    (lift_apply_of g x)

theorem encode_injective (o : A) (hm : MovesPairs P)
    (hf : Law P f) (hne : ∃ a b, f a ≠ f b) :
    Function.Injective (encode P o) := by
  obtain ⟨a,b,hab⟩ := hne
  intro x y hxy
  by_contra hn
  obtain ⟨g,hg,h⟩ := hm x y hn a b (fun e => hab (congrArg f e))
  have law : Law P (fun z => f (g z)) := fun T hT => hf _ (hg T hT)
  obtain ⟨L,hL⟩ := factor o law
  have eq := congrArg L hxy
  rw [hL, hL] at eq
  have eg : f (g x) = f (g y) := sub_left_inj.mp eq
  rcases h with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · exact hab (hx ▸ hy ▸ eg)
  · exact hab (hx ▸ hy ▸ eg.symm)

/-- The letters exhaust the entire quotient. This step only needs
one Latin table; neither pair transitivity nor finiteness is required. -/
theorem encode_surjective (o : A) {T : A → A → A} (hT : P T) (ht : Latin T) :
    Function.Surjective (encode P o) := by
  obtain ⟨z,hz⟩ := (ht.2 o).2 o
  change T z o = o at hz
  have diff (x y : A) :
      encode P o (T x y) = encode P o (T z y) + encode P o (T x o) := by
    have e := encode_law P o T hT x z y o
    rw [hz, encode_origin, sub_zero] at e
    exact sub_eq_iff_eq_add.mp e
  intro u
  obtain ⟨w,rfl⟩ := QuotientAddGroup.mk'_surjective (relations P o) u
  induction w using FreeAddCommGroup.induction_on with
  | zero => exact ⟨o, by rw [map_zero, encode_origin]⟩
  | of a => exact ⟨a, rfl⟩
  | neg a _ =>
    obtain ⟨x,hx⟩ := (ht.2 o).2 a
    change T x o = a at hx
    obtain ⟨y,hy⟩ := (ht.1 x).2 o
    have e := diff x y
    rw [hy,hx,encode_origin] at e
    refine ⟨T z y, ?_⟩
    rw [map_neg]
    exact eq_neg_of_add_eq_zero_left e.symm
  | add _ _ hu hv =>
    obtain ⟨a,ha⟩ := hu
    obtain ⟨b,hb⟩ := hv
    obtain ⟨y,hy⟩ := (ht.1 z).2 a
    obtain ⟨x,hx⟩ := (ht.2 o).2 b
    change T x o = b at hx
    exact ⟨T x y, by rw [map_add, diff, hy, hx, ha, hb]⟩

theorem bijective_of_witness (o : A) (hm : MovesPairs P)
    {T : A → A → A} (hT : P T) (ht : Latin T)
    (hf : Law P f) (hne : ∃ a b, f a ≠ f b) :
    Function.Bijective (encode P o) :=
  ⟨encode_injective o hm hf hne, encode_surjective o hT ht⟩

/-- Relabeling the outputs by a table-preserving bijection induces an
additive automorphism after subtracting the image of the origin. -/
theorem affine_return (he : Function.Bijective (encode P o)) {g : A → A}
    (hg : Preserves P g) (hb : Function.Bijective g) :
    ∃ L : Space P o ≃+ Space P o, ∀ x,
      encode P o (g x) = L (encode P o x) + encode P o (g o) := by
  have law : Law P (fun x => encode P o (g x)) :=
    fun T hT => encode_law P o _ (hg T hT)
  obtain ⟨L,hL⟩ := factor o law
  have bi : Function.Bijective L := by
    constructor
    · intro a b hab
      obtain ⟨x,rfl⟩ := he.2 a
      obtain ⟨y,rfl⟩ := he.2 b
      rw [hL,hL] at hab
      exact congrArg _ (hb.1 (he.1 (sub_left_inj.mp hab)))
    · intro y
      obtain ⟨a,ha⟩ := he.2 (y + encode P o (g o))
      obtain ⟨x,rfl⟩ := hb.2 a
      exact ⟨encode P o x, by rw [hL,ha,add_sub_cancel_right]⟩
  exact ⟨AddEquiv.ofBijective L bi, fun x => (sub_eq_iff_eq_add.mp (hL x).symm)⟩

/-- The two additive automorphisms use a single coordinate system. -/
theorem affine_table (he : Function.Bijective (encode P o)) {T : A → A → A}
    (hT : P T) (ht : Latin T) (hr : Preserves P (T o))
    (hc : Preserves P (fun x => T x o)) :
    ∃ L R : Space P o ≃+ Space P o, ∀ x y,
      encode P o (T x y) =
        L (encode P o x) + R (encode P o y) + encode P o (T o o) := by
  obtain ⟨L,hL⟩ := affine_return he hc (ht.2 o)
  obtain ⟨R,hR⟩ := affine_return he hr (ht.1 o)
  refine ⟨L,R,?_⟩
  intro x y
  have e := encode_law P o T hT x o y o
  rw [hR y,add_sub_cancel_right] at e
  rw [sub_eq_iff_eq_add.mp e, hL x, ← add_assoc, add_comm (R _)]

/-- A nontrivial universal difference group by itself suffices. -/
theorem bijective_of_nontrivial (o : A) (hm : MovesPairs P)
    {T : A → A → A} (hT : P T) (ht : Latin T)
    [Nontrivial (Space P o)] :
    Function.Bijective (encode P o) := by
  obtain ⟨u,v,h⟩ := exists_pair_ne (Space P o)
  obtain ⟨a,rfl⟩ := encode_surjective o hT ht u
  obtain ⟨b,rfl⟩ := encode_surjective o hT ht v
  exact bijective_of_witness o hm hT ht (encode_law P o) ⟨a,b,h⟩

/-- A surjective table with a constant row and column kills all scalar laws. -/
theorem absorbing_constant {T : A → A → A} (hT : P T) (hf : Law P f)
    (i j : A) (row : ∀ y, T i y = T i j) (col : ∀ x, T x j = T i j)
    (onto : ∀ a, ∃ x y, T x y = a) (a : A) : f a = f (T i j) := by
  obtain ⟨x,y,rfl⟩ := onto a
  have h := hf T hT x i y j
  rw [col x, row y, sub_self] at h
  exact sub_eq_zero.mp h

end Response.QRS.Corner
