module

public import Response.ER.SendBit
@[expose] public section
open Finset
namespace Response.ER.Warning.Net
variable {S V C : Type} {G : Net S V} {h : V → Option C} {m : S → Option C}

theorem Valid.alternative (H : G.Valid m h) {v : V} (hs : h v = none) (c : C) :
    ∃ a, G.allowed m v a ∧ a ≠ c := by
  by_contra! he
  obtain ⟨a,ha⟩ := H.live v
  have hh := (H.centre v c).mpr (fun b => ⟨he b,by
    intro eq
    rw [eq,← he a ha]; exact ha⟩)
  rw [hs] at hh
  contradiction

theorem Valid.overlap (H : G.Valid m h) {i : S} {c : C} (hu : G.allowed m (G.src i) c)
    (hv : G.allowed m (G.dst i) c) : h (G.src i) = none := by
  cases he : h (G.src i) with
  | none => rfl
  | some a =>
    obtain rfl := ((H.centre _ _).mp he c).mp hu
    apply False.elim
    apply hv i rfl
    apply (H.send_iff _ _).mpr
    refine ⟨he,?_⟩
    intro b hb
    by_contra! hn
    have eq := ((H.centre _ _).mp (H.sent hb) c).mp hv
    exact hu _ (G.dst_rev i) (hb.trans (congrArg some eq.symm))

theorem Valid.shared (H : G.Valid m h) {i : S} {c : C} (hu : G.allowed m (G.src i) c)
    (hv : G.allowed m (G.dst i) c) : h (G.src i) = none ∧ h (G.dst i) = none :=
  ⟨H.overlap hu hv,H.overlap (i := G.rev i) hv (by simpa)⟩

def extendsList (G : Net S V) (m : S → Option C) (f : V → C) := ∀ v, G.allowed m v (f v)
variable {f : V → C}
theorem Valid.sent_at (H : G.Valid m h) (hf : G.extendsList m f) {i : S} {c : C}
    (he : m i = some c) : f (G.src i) = c :=
  ((H.centre _ _).mp (H.sent he) _).mp (hf _)

def residual (G : Net S V) (m : S → Option C) (i : S) :=
  ∃ c, G.allowed m (G.src i) c ∧ G.allowed m (G.dst i) c

/-- The vertices reachable along a directed residual walk with arbitrarily
long nonbacktracking history. Every such vertex is soft. -/
def exposed (G : Net S V) (m : S → Option C) (v : V) :=
  ∃ T : S → Prop, (∃ i, T i ∧ G.dst i = v) ∧
    ∀ i, T i → G.residual m i ∧ ∃ j, T j ∧ G.dst j = G.src i ∧ j ≠ G.rev i

theorem Valid.soft_of_exposed (H : G.Valid m h) {v : V} (hv : G.exposed m v) :
    h v = none := by
  obtain ⟨T,⟨i,hi,rfl⟩,he⟩ := hv
  obtain ⟨c,h₁,h₂⟩ := (he i hi).1
  exact (H.shared h₁ h₂).2
end Response.ER.Warning.Net
