module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.Push
@[expose] public section
open Finset
namespace Response.ER.Circuit
variable {E : Type} (R : E → E → Prop)

/-- Every member receives a directed edge from inside the set. -/
def Supported (s : Finset E) :=
  s.Nonempty ∧ ∀ y ∈ s, ∃ x ∈ s, R x y

def Minimal (s : Finset E) :=
  Supported R s ∧ ∀ t ⊆ s, Supported R t → t = s

theorem extract {s : Finset E} (h : Supported R s) :
    ∃ t ⊆ s, Minimal R t := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hm : Minimal R s
    · exact ⟨s,Subset.rfl,hm⟩
    have h' : ¬ ∀ t ⊆ s, Supported R t → t = s := fun h' => hm ⟨h,h'⟩
    push Not at h'
    obtain ⟨u,hu,hs,hn⟩ := h'
    obtain ⟨t,ht,hm⟩ := ih u (Finset.ssubset_iff_subset_ne.mpr ⟨hu,hn⟩) hs
    exact ⟨t,ht.trans hu,hm⟩

def Fixed (b : E → Bool) := ∀ y, b y = true ↔ ∃ x, R x y ∧ b x = true

theorem constant {b : E → Bool} (hb : Fixed R b) {s : Finset E}
    (h : Minimal R s) {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    b x = b y := by
  have help (u : E) (hu : u ∈ s) (h₀ : b u ≠ true) : ∀ v ∈ s, b v ≠ true := by
    let t := s.filter (fun z => b z ≠ true)
    have ht : Supported R t := by
      refine ⟨⟨u,mem_filter.mpr ⟨hu,h₀⟩⟩,?_⟩
      intro v hv
      obtain ⟨hw,hn⟩ := mem_filter.mp hv
      obtain ⟨a,ha,he⟩ := h.1.2 v hw
      exact ⟨a,mem_filter.mpr ⟨ha,fun eq => hn ((hb v).mpr ⟨a,he,eq⟩)⟩,he⟩
    intro v hv
    exact (mem_filter.mp (show v ∈ t from (h.2 t (filter_subset _ _) ht).symm ▸ hv)).2
  have h₁ := help x hx
  have h₂ := help y hy
  cases ex : b x <;> cases ey : b y <;> simp_all

theorem predecessor {b c : E → Bool} (hb : Fixed R b) (hc : Fixed R c)
    (y : E) (hy : b y ≠ c y) : ∃ x, R x y ∧ b x ≠ c x := by
  by_contra! hn
  have hh : b y = true ↔ c y = true := by
    rw [hb y,hc y]
    exact exists_congr fun x => and_congr_right fun h => by rw [hn x h]
  grind

def Controls (s u : Finset E) := ∀ b c, Fixed R b → Fixed R c →
  (∀ x, x ∉ s → b x = c x) → (∀ x ∈ u, b x = c x) → b = c

theorem determine [DecidableEq E] (s : Finset E) (g : ℕ)
    (h : ∀ t ⊆ s, Minimal R t → g ≤ t.card) :
    ∃ u : Finset E, g * u.card ≤ s.card ∧ Controls R s u := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases ht : ∃ t ⊆ s, Minimal R t
    · obtain ⟨t,hs,hm⟩ := ht
      obtain ⟨i,hi⟩ := hm.1.1
      have hl : s \ t ⊂ s := Finset.ssubset_iff_subset_ne.mpr
        ⟨sdiff_subset,fun e => (mem_sdiff.mp (show i ∈ s \ t from e.symm ▸ hs hi)).2 hi⟩
      obtain ⟨u,hu,hc⟩ := ih (s \ t) hl (fun v hv => h v (hv.trans sdiff_subset))
      refine ⟨insert i u,?_,?_⟩
      · have hx := Nat.mul_le_mul_left g (card_insert_le i u)
        rw [Nat.mul_add,Nat.mul_one] at hx
        rw [card_sdiff_of_subset hs] at hu
        have hg := h t hs hm
        have := card_le_card hs
        omega
      intro b c hb hc' outside agree
      apply hc b c hb hc' _ (fun j hj => agree j (mem_insert_of_mem hj))
      intro j hj
      by_cases hjs : j ∈ s
      · have hjt : j ∈ t := by
          by_contra hn
          exact hj (mem_sdiff.mpr ⟨hjs,hn⟩)
        rw [constant R hb hm hjt hi,constant R hc' hm hjt hi,agree i (mem_insert_self _ _)]
      exact outside j hjs
    refine ⟨∅,by simp,?_⟩
    intro b c hb hc outside _
    by_contra ne
    let D := s.filter (fun x => b x ≠ c x)
    have mem (x : E) (hx : b x ≠ c x) : x ∈ D :=
      mem_filter.mpr ⟨by by_contra h'; exact hx (outside x h'),hx⟩
    have hd : Supported R D := by
      obtain ⟨x,hx⟩ := Function.ne_iff.mp ne
      refine ⟨⟨x,mem x hx⟩,?_⟩
      intro y hy
      obtain ⟨z,hz,hn⟩ := predecessor R hb hc y (mem_filter.mp hy).2
      exact ⟨z,mem z hn,hz⟩
    obtain ⟨v,hv,hm⟩ := extract R hd
    exact ht ⟨v,hv.trans (filter_subset _ _),hm⟩
end Response.ER.Circuit
