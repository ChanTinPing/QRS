module

public import RegularExcess
public import Mathlib.Algebra.Group.Fin.Basic
@[expose] public section

/-! A tour visits distinct vertices, prescribing a different incoming and
outgoing socket at each vertex. Storing only its unoriented edge set removes
the choice of starting socket. -/
open Finset
open scoped Classical
noncomputable section
namespace Response.Regular.PairingLimit
namespace Long

variable {n d L : ℕ} [NeZero L]

abbrev Tour (n d L : ℕ) := (Fin L ↪ Fin n) × (Fin L → Fin 2 ↪ Fin d)

def out (z : Tour n d L) (i : Fin L) : socket n d := (z.1 i, z.2 i 0)
def inn (z : Tour n d L) (i : Fin L) : socket n d := (z.1 i, z.2 i 1)

def orient (x y : socket n d) := if x.1 < y.1 then (x,y) else (y,x)
def edge (z : Tour n d L) (i : Fin L) := orient (out z i) (inn z (i+1))
def pins (z : Tour n d L) : Pins (socket n d) := univ.image (edge z)

omit [NeZero L] in
theorem out_inj (z : Tour n d L) : Function.Injective (out z) :=
  fun _ _ h => z.1.injective (congrArg Prod.fst h)

omit [NeZero L] in
theorem inn_inj (z : Tour n d L) : Function.Injective (inn z) :=
  fun _ _ h => z.1.injective (congrArg Prod.fst h)

omit [NeZero L] in
theorem distinct (z : Tour n d L) (i j : Fin L) : out z i ≠ inn z j := by
  intro h
  have e := z.1.injective (congrArg Prod.fst h)
  subst j
  exact (by decide : (0 : Fin 2) ≠ 1) ((z.2 i).injective (congrArg Prod.snd h))

theorem orient_eq {x y u v : socket n d} (h : orient x y = orient u v) :
    (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  unfold orient at h
  split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> tauto

theorem edge_inj (z : Tour n d L) : Function.Injective (edge z) := by
  intro i j h
  rcases orient_eq h with h|h
  · exact out_inj z h.1
  · exact (distinct z _ _ h.1).elim

theorem pins_card (z : Tour n d L) : (pins z).card = L := by
  rw [pins,card_image_of_injective _ (edge_inj z),card_univ,Fintype.card_fin]

theorem edge_mem (z : Tour n d L) (i : Fin L) : edge z i ∈ pins z :=
  mem_image_of_mem _ (mem_univ _)

theorem endpoints_iff {z : Tour n d L} {x : socket n d} :
    x ∈ endpoints (pins z).toList ↔ ∃ i, x = out z i ∨ x = inn z i := by
  simp only [endpoints,List.mem_flatMap,Finset.mem_toList,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro ⟨e,he,h⟩
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    unfold edge orient at h
    have e : x = out z i ∨ x = inn z (i+1) := by split at h <;> first | exact h | exact h.symm
    exact e.elim (fun a => ⟨i,Or.inl a⟩) (fun b => ⟨i+1,Or.inr b⟩)
  · rintro ⟨i,rfl|rfl⟩
    · refine ⟨_,edge_mem z i,?_⟩
      unfold edge orient
      split <;> simp
    · refine ⟨_,edge_mem z (i-1),?_⟩
      unfold edge orient
      rw [sub_add_cancel]
      split <;> simp

theorem endpoints_card (z : Tour n d L) :
    (endpoints (pins z).toList).toFinset.card = 2*L := by
  have eq : (endpoints (pins z).toList).toFinset =
      univ.image (out z) ∪ univ.image (inn z) := by
    ext x
    simp only [List.mem_toFinset,endpoints_iff,mem_union,mem_image,mem_univ,true_and]
    grind
  have dj : Disjoint (univ.image (out z)) (univ.image (inn z)) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,e⟩ := mem_image.mp hy
    exact distinct z i j e.symm
  rw [eq,card_union_of_disjoint dj,card_image_of_injective _ (out_inj z),
    card_image_of_injective _ (inn_inj z),card_univ,Fintype.card_fin,two_mul]

theorem endpoints_nodup (z : Tour n d L) : (endpoints (pins z).toList).Nodup := by
  apply (Multiset.toFinset_card_eq_card_iff_nodup
    (m:=(↑(endpoints (pins z).toList) : Multiset (socket n d)))).mp
  change (endpoints (pins z).toList).toFinset.card = (endpoints (pins z).toList).length
  rw [endpoints_card,ep_size,length_toList,pins_card]

theorem vertices_iff {z : Tour n d L} {v : Fin n} {s : Finset (Fin L)} :
    v ∈ vertices (s.image (edge z)) ↔ ∃ i ∈ s, v = z.1 i ∨ v = z.1 (i+1) := by
  simp only [vertices,image_image,mem_union,mem_image,Function.comp_apply]
  constructor
  · rintro (⟨i,hi,rfl⟩|⟨i,hi,rfl⟩) <;> refine ⟨i,hi,?_⟩ <;>
      unfold edge orient out inn <;> split <;> simp
  · rintro ⟨i,hi,h⟩
    have e : (edge z i).1.1 = v ∨ (edge z i).2.1 = v := by
      unfold edge orient out inn
      split <;> simp only <;> grind
    exact e.imp (fun a => ⟨i,hi,a⟩) (fun a => ⟨i,hi,a⟩)

theorem vertices_pins (z : Tour n d L) : vertices (pins z) = univ.image z.1 := by
  ext v
  rw [pins,vertices_iff,mem_image]
  constructor
  · rintro ⟨i,_,h|h⟩
    · exact ⟨i,mem_univ _,h.symm⟩
    · exact ⟨i+1,mem_univ _,h.symm⟩
  · rintro ⟨i,hi,rfl⟩
    exact ⟨i,hi,Or.inl rfl⟩

open Fin.NatCast in
theorem propagate {p : Fin L → Prop} (i : Fin L) (hi : p i)
    (step : ∀ j, p j → p (j+1)) (j : Fin L) : p j := by
  have h : ∀ a : ℕ, p ((a : Fin L)+i) := by
    intro a
    induction a with
    | zero => simpa
    | succ a ih => simpa only [Nat.cast_succ,add_right_comm _ (1 : Fin L) i] using step _ ih
  have e : ((j-i).val : Fin L) = j-i := by
    apply Fin.ext
    rw [Fin.val_natCast,Nat.mod_eq_of_lt (j-i).isLt]
  simpa only [e,sub_add_cancel] using h (j-i).val

theorem circuit (z : Tour n d L) : Circuit (pins z) := by
  refine ⟨?_,?_,endpoints_nodup z⟩
  · rw [vertices_pins,card_image_of_injective _ z.1.injective,card_univ,
      Fintype.card_fin,pins_card]
  intro Q hs hn
  let s := univ.filter (fun i => edge z i ∈ Q)
  have eq : s.image (edge z) = Q := by
    ext e
    constructor
    · rintro he
      obtain ⟨i,hi,rfl⟩ := mem_image.mp he
      exact (mem_filter.mp hi).2
    · intro he
      obtain ⟨i,hi,rfl⟩ := mem_image.mp (hs.1 he)
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,he⟩,rfl⟩
  rw [← eq,card_image_of_injective _ (edge_inj z)]
  have sub : s.image z.1 ⊆ vertices (s.image (edge z)) := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    exact vertices_iff.mpr ⟨i,hi,Or.inl rfl⟩
  by_contra! h
  have same := eq_of_subset_of_card_le sub (by
    rw [card_image_of_injective _ z.1.injective]
    exact h)
  have step (i : Fin L) (hi : i ∈ s) : i+1 ∈ s := by
    have mem : z.1 (i+1) ∈ s.image z.1 := by
      rw [same]
      exact vertices_iff.mpr ⟨i,hi,Or.inr rfl⟩
    obtain ⟨j,hj,e⟩ := mem_image.mp mem
    exact z.1.injective e ▸ hj
  obtain ⟨e,he⟩ := hn
  obtain ⟨i,_,rfl⟩ := mem_image.mp (hs.1 he)
  have all := propagate (p:=fun j => j ∈ s) i (mem_filter.mpr ⟨mem_univ _,he⟩) step
  apply hs.2
  intro e he
  obtain ⟨j,_,rfl⟩ := mem_image.mp he
  exact (mem_filter.mp (all j)).2

theorem adjacent (hL : 1 < L) (z : Tour n d L) (i : Fin L) :
    (out z i).1 ≠ (inn z (i+1)).1 := by
  have h : (1 : Fin L) ≠ 0 := by
    intro e
    have h1 := congrArg Fin.val e
    rw [Fin.val_one',Nat.mod_eq_of_lt hL,Fin.val_zero] at h1
    omega
  exact fun e => h (add_left_cancel ((z.1.injective e).symm.trans (add_zero _).symm))

end Long

open Long

/-- Distinct socket embeddings of an unoriented simple cycle of length `i+3`. -/
def longPins (n d i : ℕ) : Finset (Pins (socket n d)) :=
  (univ : Finset (Tour n d (i+3))).image pins

theorem mem_longPins {n d i : ℕ} {P : Pins (socket n d)} :
    P ∈ longPins n d i ↔ ∃ z : Tour n d (i+3), pins z = P := by
  simp only [longPins,mem_image,mem_univ,true_and]

theorem long_circuit {n d : ℕ} (i : ℕ) (P : Pins (socket n d))
    (h : P ∈ longPins n d i) : Circuit P := by
  obtain ⟨z,rfl⟩ := mem_longPins.mp h
  exact circuit z

theorem long_size {n d : ℕ} (i : ℕ) (P : Pins (socket n d))
    (h : P ∈ longPins n d i) : P.card = i+3 := by
  obtain ⟨z,rfl⟩ := mem_longPins.mp h
  exact pins_card z

theorem long_forward {n d : ℕ} (i : ℕ) (P : Pins (socket n d))
    (h : P ∈ longPins n d i) (e : socket n d × socket n d) (he : e ∈ P) :
    e.1.1 < e.2.1 ∨ (e.1.1 = e.2.1 ∧ e.1.2 < e.2.2) := by
  obtain ⟨z,rfl⟩ := mem_longPins.mp h
  obtain ⟨j,_,rfl⟩ := mem_image.mp he
  have a := Long.adjacent (by omega) z j
  left
  unfold edge orient
  split
  · assumption
  · exact lt_of_le_of_ne (le_of_not_gt (by assumption)) a.symm

end Response.Regular.PairingLimit
