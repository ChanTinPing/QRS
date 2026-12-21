module

public import Response.ER.Pack
public import Mathlib.Tactic.Tauto
@[expose] public section
namespace Response.ER.Warning
variable {S V C : Type}

/-- A socket is also the name of the directed edge leaving through it.
Paired sockets may belong to the same vertex. -/
structure Net (S V : Type) where
  src : S → V
  rev : S → S
  turn : Function.Involutive rev

namespace Net
variable (G : Net S V)
def dst (i : S) := G.src (G.rev i)
def allowed (m : S → Option C) (v : V) (c : C) :=
  ∀ i, G.dst i = v → m i ≠ some c
def other (m : S → Option C) (j : S) (c : C) :=
  ∀ i, G.dst i = G.src j → i ≠ G.rev j → m i ≠ some c

structure Valid (m : S → Option C) (h : V → Option C) : Prop where
  live : ∀ v, ∃ c, G.allowed m v c
  centre : ∀ v c, h v = some c ↔ ∀ a, G.allowed m v a ↔ a = c
  send : ∀ i c, m i = some c ↔ ∀ a, G.other m i a ↔ a = c

@[simp] theorem dst_rev (i : S) : G.dst (G.rev i) = G.src i := by
  rw [dst,G.turn i]

variable {G} {m : S → Option C} {h : V → Option C}

theorem Valid.sent (H : G.Valid m h) {i : S} {c : C} (hc : m i = some c) :
    h (G.src i) = some c := by
  have ha (a : C) (h₀ : G.allowed m (G.src i) a) : a = c :=
    ((H.send i c).mp hc a).mp fun j hj _ => h₀ j hj
  obtain ⟨a,h₀⟩ := H.live (G.src i)
  rw [ha a h₀] at h₀
  exact (H.centre _ _).mpr fun b => ⟨ha b,fun he => he.symm ▸ h₀⟩

theorem Valid.silent (H : G.Valid m h) {i : S} (hh : h (G.src i) = none) :
    m i = none := by
  cases hi : m i with
  | none => rfl
  | some c => rw [H.sent hi] at hh; contradiction

theorem Valid.send_iff (H : G.Valid m h) (i : S) (c : C) :
    m i = some c ↔ h (G.src i) = some c ∧
      ∀ a, m (G.rev i) = some a → ∃ j, G.dst j = G.src i ∧ j ≠ G.rev i ∧ m j = some a := by
  constructor
  · intro hc
    refine ⟨H.sent hc,?_⟩
    intro a ha
    by_contra! hn
    have he := ((H.send i c).mp hc a).mp hn
    exact ((H.centre _ _).mp (H.sent hc) a).mpr he _ (G.dst_rev i) ha
  rintro ⟨hh,hr⟩
  apply (H.send i c).mpr
  intro a
  rw [← (H.centre _ _).mp hh a]
  refine ⟨fun ho j hj hj' => ?_,fun h₀ j hj _ => h₀ j hj⟩
  by_cases ne : j = G.rev i
  · subst j
    obtain ⟨l,hl,hl',he⟩ := hr a hj'
    exact ho l hl hl' he
  exact ho j hj ne hj'

theorem Valid.wild (H : G.Valid m h) {i : S} (hn : m (G.rev i) = none) :
    m i = h (G.src i) := by
  cases hh : h (G.src i) with
  | none => exact H.silent hh
  | some c => exact (H.send_iff _ _).mpr ⟨hh,by simp [hn]⟩

theorem Valid.distinct (H : G.Valid m h) {i : S} {c : C} (hc : h (G.src i) = some c) :
    h (G.dst i) ≠ some c := by
  intro hd
  have hn : m (G.rev i) = none := by
    cases hi : m (G.rev i) with
    | none => rfl
    | some a =>
      have hx : some a = some c := (H.sent hi).symm.trans hd
      exact (((H.centre _ _).mp hc c).mpr rfl _ (G.dst_rev i) (hi.trans hx)).elim
  exact ((H.centre _ _).mp hd c).mpr rfl i rfl ((H.wild hn).trans hc)

end Net
end Response.ER.Warning
