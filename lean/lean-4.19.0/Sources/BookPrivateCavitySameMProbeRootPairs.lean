module

public import BookPrivateCavitySameMProbeCovariance
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

def RootPair (V : Type*) := {s : Finset V // s.card=2}
instance : Fintype (RootPair V) := inferInstanceAs (Fintype {s : Finset V // s.card=2})

def pairBlocked (i j : RootPair V) : Bool := decide (¬Disjoint i.1 j.1)

omit [Fintype V] in
theorem pairBlocked_symm (i j : RootPair V) : pairBlocked i j=pairBlocked j i := by
  unfold pairBlocked
  by_cases h : Disjoint i.1 j.1
  · have h' : Disjoint j.1 i.1 := h.symm
    simp [h,h']
  · have h' : ¬Disjoint j.1 i.1 := fun hh => h hh.symm
    simp [h,h']

omit [DecidableEq V] in
theorem rootPair_card : Fintype.card (RootPair V)=(Fintype.card V).choose 2 := by
  change Fintype.card {s : Finset V // s.card=2}=_
  rw [Fintype.card_subtype]
  have hp : (Finset.univ.filter fun s : Finset V => s.card=2)=(Finset.univ : Finset V).powersetCard 2 := by
    ext p
    simp [Finset.mem_powersetCard]
  rw [hp,Finset.card_powersetCard,Finset.card_univ]

theorem disjointRootPairs_card (i : RootPair V) :
    ((Finset.univ : Finset (RootPair V)).filter (fun j => Disjoint i.1 j.1)).card =
      (Fintype.card V-2).choose 2 := by
  let f : RootPair V ↪ Finset V := ⟨Subtype.val,Subtype.val_injective⟩
  have h :
      (((Finset.univ : Finset (RootPair V)).filter (fun j => Disjoint i.1 j.1)).map f) =
        (i.1ᶜ).powersetCard 2 := by
    ext s
    rw [Finset.mem_map,Finset.mem_powersetCard]
    constructor
    · rintro ⟨j,hj,rfl⟩
      have hd := Finset.disjoint_left.mp (Finset.mem_filter.mp hj).2
      exact ⟨fun x hx => Finset.mem_compl.mpr (fun hi => hd hi hx),j.2⟩
    · rintro ⟨hs,hc⟩
      exact ⟨⟨s,hc⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.disjoint_left.mpr
        (fun x hi hx => Finset.mem_compl.mp (hs hx) hi)⟩,rfl⟩
  have hc := congrArg Finset.card h
  rw [Finset.card_map,Finset.card_powersetCard,Finset.card_compl,i.2] at hc
  exact hc

theorem blockedRootPairs_card (i : RootPair V) :
    (blockedPairs pairBlocked i).card =
      (Fintype.card V).choose 2 - (Fintype.card V-2).choose 2 := by
  have h := Finset.filter_card_add_filter_neg_card_eq_card
    (s:=(Finset.univ : Finset (RootPair V))) (fun j => Disjoint i.1 j.1)
  rw [disjointRootPairs_card,Finset.card_univ,rootPair_card] at h
  have h' : blockedPairs pairBlocked i=(Finset.univ : Finset (RootPair V)).filter (fun j => ¬Disjoint i.1 j.1) := by
    ext j
    simp [blockedPairs,pairBlocked]
  rw [h']
  omega

theorem disjointRootPairs_covNumerator (z : RootPair V→ℝ) (hz : (∑ i,z i)=0) :
    |∑ i,∑ j, if Disjoint i.1 j.1 then z i*z j else 0| ≤
      ((Fintype.card V).choose 2 - (Fintype.card V-2).choose 2 : ℕ)*(∑ i,(z i)^2) := by
  simpa [pairBlocked,Bool.not_eq_true] using
    allowedSymmCovNumerator_of_centered pairBlocked pairBlocked_symm _ blockedRootPairs_card z hz

theorem disjointRootPairs_cov_average (z : RootPair V→ℝ) (hz : (∑ i,z i)=0)
    (hn : 4≤Fintype.card V) :
    |(∑ i,∑ j, if Disjoint i.1 j.1 then z i*z j else 0) /
      (((Fintype.card V).choose 2 : ℝ)*((Fintype.card V-2).choose 2 : ℝ))| ≤
      (((Fintype.card V).choose 2 - (Fintype.card V-2).choose 2 : ℕ) : ℝ) /
        ((Fintype.card V-2).choose 2 : ℝ) *
          ((∑ i,(z i)^2) / ((Fintype.card V).choose 2 : ℝ)) := by
  have hN : 0<((Fintype.card V).choose 2 : ℝ) := by
    exact_mod_cast Nat.choose_pos (show 2≤Fintype.card V by omega)
  have hM : 0<((Fintype.card V-2).choose 2 : ℝ) := by
    exact_mod_cast Nat.choose_pos (show 2≤Fintype.card V-2 by omega)
  rw [abs_div,abs_of_nonneg (mul_nonneg hN.le hM.le)]
  calc
    _ ≤ _ := div_le_div_of_nonneg_right (disjointRootPairs_covNumerator z hz) (mul_nonneg hN.le hM.le)
    _ = _ := by ring

end JSP960.BookPrivateCavity.SameM
