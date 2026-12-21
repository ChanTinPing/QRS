module

public import Response.Regular.TwinMenus
@[expose] public section

open Finset Response.ER Response.ER.Warning
open scoped Classical
noncomputable section
namespace Response.Regular.Twin
variable {V C S T L : Type}

def samePair (D F : Bool → C) := F = D ∨ F = (fun b => D (!b))

theorem mate_pair {D E : Bool → C} (d : D false ≠ D true) (e : E false ≠ E true) :
    ∃ F, samePair D F ∧ ∀ b, E b ≠ F b := by
  by_cases q : ∀ b, E b ≠ D b
  · exact ⟨D,Or.inl rfl,q⟩
  push Not at q
  obtain ⟨t,h⟩ := q
  refine ⟨fun b => D (!b),Or.inr rfl,?_⟩
  intro b g
  cases t <;> cases b <;> simp only [Bool.not_true,Bool.not_false] at h g
  · exact d (h.symm.trans g)
  · exact e (h.trans g.symm)
  · exact e (g.trans h.symm)
  · exact d (g.symm.trans h)

theorem samePair.distinct {D F : Bool → C} (e : samePair D F)
    (h : D false ≠ D true) : F false ≠ F true := by
  rcases e with rfl|rfl
  · exact h
  · exact h.symm

theorem samePair.preserve {D F : V → Bool → C} (e : ∀ v, samePair (D v) (F v))
    (f : T → V → C → ℝ) (t : T) (v : V) :
    pairMean f F t v = pairMean f D t v := by
  rcases e v with q|q
  · simp [pairMean,q]
  · simp [pairMean,q,add_comm]

variable {G : Net S V} {m : S → Option C} {h : V → Option C} {D : V → Bool → C}

theorem extend_pairs (H : G.Valid m h) (hr : ∀ i, G.rev i ≠ i)
    (d : TwoChoices G m h D) (A : Finset V) (hs : ∀ v ∈ A, ¬ G.exposed m v) :
    ∃ F : V → Bool → C, (∀ v, samePair (D v) (F v)) ∧ ∀ i, G.active m A i →
      ∀ b, F (G.src i) b ≠ F (G.dst i) b := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with z|hn
    · exact ⟨D,fun _ => Or.inl rfl,by simp [Net.active,z]⟩
    obtain ⟨v,hv,leaf⟩ := Net.leaf hn hs
    obtain ⟨F,e,proper⟩ := ih (A.erase v) (erase_ssubset hv)
      (fun _ q => hs _ (mem_of_mem_erase q))
    have step : ∃ K, samePair (D v) K ∧
        ∀ i, G.active m A i → G.dst i = v → ∀ b, F (G.src i) b ≠ K b := by
      by_cases existsEdge : ∃ i, G.active m A i ∧ G.dst i = v
      · obtain ⟨i,hi,eq⟩ := existsEdge
        obtain ⟨c,l,r⟩ := hi.1
        obtain ⟨a,b⟩ := H.shared l r
        obtain ⟨K,w,u⟩ := mate_pair (d.distinct v (eq ▸ b))
          ((e _).distinct (d.distinct _ a))
        exact ⟨K,w,fun j hj hj' => by rw [leaf j i hj hi hj' eq]; exact u⟩
      exact ⟨D v,Or.inl rfl,fun i hi eq => (existsEdge ⟨i,hi,eq⟩).elim⟩
    obtain ⟨K,k,avoid⟩ := step
    refine ⟨Function.update F v K,?_,?_⟩
    · intro x
      by_cases hx : x = v
      · subst x; simpa using k
      · simpa only [Function.update_of_ne hx] using e x
    intro i hi b
    have ne : G.src i ≠ G.dst i := fun z => hs _ hi.2.1 (Net.no_loop hr hi.1 z)
    by_cases t : G.dst i = v
    · have a : G.src i ≠ v := t ▸ ne
      simpa only [t,Function.update_self,Function.update_of_ne a] using avoid i hi t b
    by_cases l : G.src i = v
    · have back : G.active m A (G.rev i) :=
        ⟨Net.reversed hi.1,hi.2.2,by rw [Net.dst_rev];exact hi.2.1⟩
      simp only [l,Function.update_self,Function.update_of_ne t]
      exact (avoid (G.rev i) back ((G.dst_rev i).trans l) b).symm
    have active : G.active m (A.erase v) i :=
      ⟨hi.1,mem_erase.mpr ⟨l,hi.2.1⟩,mem_erase.mpr ⟨t,hi.2.2⟩⟩
    simpa only [Function.update_of_ne l,Function.update_of_ne t] using proper i active b

end Response.Regular.Twin
