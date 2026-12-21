module

public import TrueFourCycleIndependentOffFreshNativeChartSignedRelativeOne
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

theorem off_fresh_shared_index_zero (t u : Offer) (l r : Edge) (L R : DegreeGateWord) :
    DegreeGateSharedIndex ((t,l)::L) ((u,r)::R) 0 ↔ t=u := by
  constructor
  · rintro ⟨_,_,h⟩
    exact congrArg Prod.snd h
  · intro h
    subst u
    exact ⟨by simp,by simp,rfl⟩

theorem off_fresh_shared_index_succ (x y : Offer×Edge) (L R : DegreeGateWord) (i : ℕ) :
    DegreeGateSharedIndex (x::L) (y::R) (i+1) ↔
      x=y ∧ DegreeGateSharedIndex L R i := by
  constructor
  · rintro ⟨hL,hR,h⟩
    have hl : i<L.length := by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using hL
    have hr : i<R.length := by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using hR
    have hP := congrArg Prod.fst h
    change x::(L.take i)=y::(R.take i) at hP
    obtain ⟨he,hTake⟩ := List.cons.inj hP
    have hs := congrArg Prod.snd h
    exact ⟨he,⟨hl,hr,Prod.ext hTake hs⟩⟩
  · rintro ⟨rfl,⟨hl,hr,h⟩⟩
    refine ⟨by simpa using Nat.succ_lt_succ hl,by simpa using Nat.succ_lt_succ hr,?_⟩
    have hs := congrArg Prod.snd h
    exact Prod.ext (congrArg (List.cons _) (congrArg Prod.fst h)) hs

/-- The actual recursive Boolean sign exponent is the number of
distinct selected positive occurrences plus the two terminal signs.
This is the common-trunk index, not the sum of both spine lengths. -/
theorem off_fresh_native_exponent_is_pooled_length
    (d : ℕ) (m n : DegreeGateWordOffer) (k : ℕ)
    (hm : m.1.length<d) (hn : n.1.length<d)
    (hkm : k≤m.1.length) (hkn : k≤n.1.length)
    (hk : ∀ i,DegreeGateSharedIndex m.1 n.1 i↔i<k) :
    offFreshNativeSignedExponent d m n=(m.1.length-k)+(n.1.length-k)+k+2 := by
  induction d generalizing m n k with
  | zero => omega
  | succ d ih =>
    obtain ⟨L,a⟩ := m
    obtain ⟨R,b⟩ := n
    cases L with
    | nil =>
      have hK : k=0 := by simp at hkm; omega
      subst k
      cases R with
      | nil => rfl
      | cons x R => obtain ⟨t,r⟩ := x; simp [offFreshNativeSignedExponent]
    | cons x L =>
      obtain ⟨t,l⟩ := x
      cases R with
      | nil =>
        have hK : k=0 := by simp at hkn; omega
        subst k
        simp [offFreshNativeSignedExponent]
      | cons y R =>
        obtain ⟨u,r⟩ := y
        by_cases hType : t=u
        · subst u
          have hPos : 0<k := (hk 0).mp ((off_fresh_shared_index_zero t t l r L R).mpr rfl)
          by_cases hChild : l=r
          · subst r
            have hCut (i : ℕ) : DegreeGateSharedIndex L R i↔i<k-1 := by
              rw [←show DegreeGateSharedIndex ((t,l)::L) ((t,l)::R) (i+1) ↔
                  DegreeGateSharedIndex L R i from by simp [off_fresh_shared_index_succ],hk]
              omega
            have hLow := ih (L,a) (R,b) (k-1) (by simpa using hm) (by simpa using hn)
              (by simp only [Prod.fst,List.length_cons] at hkm ⊢; omega)
              (by simp only [Prod.fst,List.length_cons] at hkn ⊢; omega)
              hCut
            simp only [offFreshNativeSignedExponent,if_pos rfl,Prod.fst,List.length_cons]
            rw [hLow]
            simp only [Prod.fst,if_true]
            omega
          · have hOne : k=1 := by
              have hNot : ¬ DegreeGateSharedIndex ((t,l)::L) ((t,r)::R) 1 := by
                rw [show 1=0+1 by rfl,off_fresh_shared_index_succ]
                simp [hChild]
              have hLE : ¬1<k := fun h=>hNot ((hk 1).mpr h)
              omega
            subst k
            simp [offFreshNativeSignedExponent,hChild]
        · have hZero : k=0 := by
            have hNot : ¬DegreeGateSharedIndex ((t,l)::L) ((u,r)::R) 0 := by
              simp [off_fresh_shared_index_zero,hType]
            have hLE : ¬0<k := fun h=>hNot ((hk 0).mpr h)
            omega
          subst k
          simp [offFreshNativeSignedExponent,hType]

#print axioms off_fresh_native_exponent_is_pooled_length
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
