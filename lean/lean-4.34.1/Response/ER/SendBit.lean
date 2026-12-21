module

public import Response.ER.Net
@[expose] public section
open Finset
noncomputable section
namespace Response.ER.Warning.Net
variable {S V C : Type} (G : Net S V) (h : V → Option C)

def follows (i j : S) := G.dst i = G.src j ∧ i ≠ G.rev j ∧
  h (G.src i) = h (G.dst j)

def bit (m : S → Option C) (i : S) := (h (G.dst i)).isSome && (m i).isSome

variable {G h} {m : S → Option C}

theorem both_hard (H : G.Valid m h) {i : S} {c : C} (hd : h (G.dst i) = some c)
    (hs : h (G.src i) ≠ none) :
    m i ≠ none ↔ ∃ j, G.dst j = G.src i ∧ j ≠ G.rev i ∧ m j = some c := by
  obtain ⟨a,ha⟩ := Option.ne_none_iff_exists'.mp hs
  have he : c ≠ a := fun e => H.distinct ha (hd.trans (congrArg some e))
  constructor
  · intro hi
    obtain ⟨b,hb⟩ := Option.ne_none_iff_exists'.mp hi
    have hba := Option.some.inj ((H.sent hb).symm.trans ha)
    subst b
    by_contra! hn
    exact he (((H.send i a).mp hb c).mp hn)
  intro hw
  have hit : m i = some a := by
    apply (H.send_iff i a).mpr
    refine ⟨ha,?_⟩
    intro d hd'
    have eq := Option.some.inj ((H.sent hd').symm.trans hd)
    exact eq.symm ▸ hw
  simp [hit]

theorem fixed (H : G.Valid m h) : Circuit.Fixed (G.follows h) (G.bit h m) := by
  intro i
  simp only [bit,Bool.and_eq_true,Option.isSome_iff_ne_none]
  constructor
  · rintro ⟨hd,hi⟩
    obtain ⟨c,hc⟩ := Option.ne_none_iff_exists'.mp hd
    obtain ⟨a,ha⟩ := Option.ne_none_iff_exists'.mp hi
    have hx : h (G.src i) ≠ none := by simp [H.sent ha]
    obtain ⟨j,hj,hn,hm⟩ := (both_hard H hc hx).mp hi
    exact ⟨j,⟨hj,hn,(H.sent hm).trans hc.symm⟩,hj.symm ▸ hx,by simp [hm]⟩
  rintro ⟨j,⟨hj,hn,he⟩,hs,hj'⟩
  obtain ⟨c,hc⟩ := Option.ne_none_iff_exists'.mp hj'
  have hd := he.symm.trans (H.sent hc)
  exact ⟨by simp [hd],(both_hard H hd (hj ▸ hs)).mpr ⟨j,hj,hn,hc⟩⟩

theorem recover (H : G.Valid m h) (i : S) :
    m i = if h (G.dst i) = none ∨ G.bit h m i = true then h (G.src i) else none := by
  by_cases hd : h (G.dst i) = none
  · rw [ite_eq_left (Or.inl hd)]
    exact H.wild (H.silent (i := G.rev i) hd)
  cases hm : m i with
  | none => simp [bit,hm,hd]
  | some c => simp [bit,hm,hd,H.sent hm]

theorem injective {m' : S → Option C} (H : G.Valid m h) (H' : G.Valid m' h)
    (he : G.bit h m = G.bit h m') : m = m' := by
  funext i
  rw [recover H i,recover H' i,he]
end Response.ER.Warning.Net
