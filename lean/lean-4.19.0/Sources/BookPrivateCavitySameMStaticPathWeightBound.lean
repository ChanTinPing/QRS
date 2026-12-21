module

public import BookPrivateCavitySameMStaticActualChordWeight
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open Reservoir
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem path_weight_le_chord_count (A : V→V→Bool) (u v x y : V)
    (k : ℕ) (w : List V) (m : ℝ) (hSym : ∀ a b,A a b=A b a)
    (hW : IsHostWalkFrom (xorNeighborhood A u v) (k+1) x w)
    (hLast : w.getLast?=some y) (hLastD : w.getLastD v=y) :
    |orderedXorPathWeight A u v m w| ≤ |m|+
      ((closedChordWitness (fullNeighbors A) (k+1) x).filter (fun q=>q.1=w)).card := by
  have hx := physicalXorPath_start_tip A u v k x w hW
  have hy : xorTip A u v y := hLastD ▸ xorWalk_last_tip A u v (k+1) x w hW hx v
  have hsign (z : V) (hz : xorTip A u v z) : |tipSign A u v z|=1 := by
    obtain ⟨_,_,hn⟩ := hz
    cases h₁ : A u z <;> cases h₂ : A v z <;> simp [tipSign,edgeWeight,h₁,h₂] at hn ⊢
  have hw : (exteriorWitnessRoster A u v x y).card ≤
      ((closedChordWitness (fullNeighbors A) (k+1) x).filter (fun q=>q.1=w)).card := by
    apply Finset.card_le_card_of_injOn (fun z=> (w,z))
    · intro z hz
      exact Finset.mem_filter.mpr ⟨exteriorWitness_in_chord A u v x y (k+1) w hSym hW hLast z hz,rfl⟩
    · intro a _ b _ h
      exact congrArg Prod.snd h
  unfold orderedXorPathWeight
  rw [hostWalk_first _ _ _ _ hW u,hLastD,abs_mul,abs_mul,hsign x hx,hsign y hy,
    one_mul,one_mul,tipPairWeight,exterior_codegree_card]
  have hc : (0:ℝ)≤(exteriorWitnessRoster A u v x y).card := by positivity
  have hb := abs_add_le ((exteriorWitnessRoster A u v x y).card:ℝ) (-m)
  rw [abs_of_nonneg hc,abs_neg] at hb
  exact hb.trans (by
    rw [add_comm |m|]
    exact add_le_add_right (by exact_mod_cast hw) _)

end JSP960.BookPrivateCavity.SameM
