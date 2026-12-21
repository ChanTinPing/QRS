module

public import SATEnergyPinnedPool
@[expose] public section

/-!
# Revealing an adaptive mate transcript is exactly a pin history

A query can choose any socket as a function of all previously returned
mates. Fix a realized transcript. Conditioning on that adaptive event is
equivalent to fixing the corresponding mate values, with the partner
endpoints included for free by involutivity. Thus the physical
same-history kernel used for a subsequent query is not merely formal.
-/
noncomputable section
open scoped Classical BigOperators
namespace Response.SATModel.EnergyBridge
open Finset Response.SATGraph Response.ER

variable {S A : Type} {rev : A → A} {col : S → A}

/-- A hole is returned as a self-mate. -/
def mateTrace (P : Pairing rev col) (next : List (S × S) → S) : ℕ → List (S × S)
  | 0 => []
  | n+1 =>
    let old := mateTrace P next n
    let x := next old
    old ++ [(x,P.mate x)]

theorem mateTrace_entries (P : Pairing rev col) (next : List (S × S) → S) (n : ℕ) :
    ∀ d ∈ mateTrace P next n, P.mate d.1 = d.2 := by
  induction n with
  | zero => simp [mateTrace]
  | succ n ih =>
    intro d hd
    rw [mateTrace,List.mem_append,List.mem_singleton] at hd
    rcases hd with hd | rfl
    · exact ih d hd
    · rfl

theorem mateTrace_iff_entries (P Q : Pairing rev col) (next : List (S × S) → S) (n : ℕ) :
    mateTrace Q next n = mateTrace P next n ↔
      ∀ d ∈ mateTrace P next n, Q.mate d.1 = d.2 := by
  constructor
  · intro he d hd
    exact mateTrace_entries Q next n d (he.symm ▸ hd)
  · induction n with
    | zero => simp [mateTrace]
    | succ n ih =>
      intro h
      have hold := ih (fun d hd => h d (List.mem_append.mpr (Or.inl hd)))
      have hnew : Q.mate (next (mateTrace P next n)) = P.mate (next (mateTrace P next n)) :=
        h _ (List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl)))
      simp only [mateTrace,hold,hnew]

def tracePins (P : Pairing rev col) (next : List (S × S) → S) (n : ℕ) : Finset S :=
  (mateTrace P next n).toFinset.image Prod.fst ∪ (mateTrace P next n).toFinset.image Prod.snd

theorem tracePins_closed (P : Pairing rev col) (next : List (S × S) → S) (n : ℕ)
    (x : S) (hx : x ∈ tracePins P next n) : P.mate x ∈ tracePins P next n := by
  rcases Finset.mem_union.mp hx with h | h
  · obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨z,hz,(mateTrace_entries P next n z (List.mem_toFinset.mp hz)).symm⟩)
  · obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
    have he := mateTrace_entries P next n z (List.mem_toFinset.mp hz)
    exact Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨z,hz,by rw [← he,P.mate_mate]⟩)

theorem mateTrace_iff_pins (P Q : Pairing rev col) (next : List (S × S) → S) (n : ℕ) :
    mateTrace Q next n = mateTrace P next n ↔
      ∀ x ∈ tracePins P next n, Q.mate x = P.mate x := by
  rw [mateTrace_iff_entries]
  constructor
  · intro he x hx
    rcases Finset.mem_union.mp hx with h | h
    · obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
      exact (he z (List.mem_toFinset.mp hz)).trans
        (mateTrace_entries P next n z (List.mem_toFinset.mp hz)).symm
    · obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
      have hp := mateTrace_entries P next n z (List.mem_toFinset.mp hz)
      have hq := he z (List.mem_toFinset.mp hz)
      calc
        Q.mate z.2 = z.1 := by rw [← hq,Q.mate_mate]
        _ = P.mate z.2 := by rw [← hp,P.mate_mate]
  · intro he d hd
    have hp := mateTrace_entries P next n d hd
    exact (he d.1 (Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨d,List.mem_toFinset.mpr hd,rfl⟩))).trans hp

def adaptive_pool_equiv [Fintype S] {stock : A → ℕ}
    (P : Pairing.Pool rev col stock) (next : List (S × S) → S) (n : ℕ) :
    {Q : Pairing.Pool rev col stock // mateTrace Q.val next n = mateTrace P.val next n} ≃
      PinnedPool rev col stock (tracePins P.val next n) P.val.mate :=
  Equiv.subtypeEquiv (Equiv.refl _) (fun Q => mateTrace_iff_pins P.val Q.val next n)

#print axioms mateTrace_iff_entries
#print axioms tracePins_closed
#print axioms mateTrace_iff_pins
#print axioms adaptive_pool_equiv
end Response.SATModel.EnergyBridge
