module

public import BookPrivateCavityBFLForwardSidePhysicalTail
public import BookPrivateCavityBFLForwardSideJump
@[expose] public section

namespace JSP960.BookPrivateCavity
open JSP960.RemovalTerminalLaw JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
open scoped BigOperators
noncomputable local instance (P : Prop) : Decidable P := Classical.propDecidable P

theorem guardedHostMean_exists_indicator {J : Type*} [Fintype J]
    (T : Finset Offer) (good : ℕ→Graph→Prop) (P : J→Graph→Prop)
    (n i : ℕ) (g : Graph) :
    guardedHostMean T good (fun H => if ∃ j,P j H then (1:ℝ) else 0) n i g ≤
      ∑ j : J, guardedHostMean T good (fun H => if P j H then (1:ℝ) else 0) n i g := by
  classical
  let hj (j : J) (H : Graph) := if P j H then (1:ℝ) else 0
  have hdom (H : Graph) : (if ∃ j,P j H then (1:ℝ) else 0) ≤ ∑ j : J, hj j H := by
    split
    · rename_i he
      obtain ⟨j,hJ⟩ := he
      have hJ' : hj j H=1 := by simp [hj,hJ]
      rw [← hJ']
      exact Finset.single_le_sum (f:=fun j => hj j H)
        (fun j _ => by dsimp [hj]; split <;> norm_num) (Finset.mem_univ _)
    · exact Finset.sum_nonneg (fun j _ => by dsimp [hj]; split <;> norm_num)
  apply (guardedHostMean_mono T good _ _ hdom n i g).trans
  rw [guardedHostMean_finite_sum]

theorem side_actual_jump_bad_implies_pin {k N : ℕ}
    (F : ForwardSideFan k) (root : ℕ→Fin N) (B : ℝ) (hB : 0≤B)
    (G : Graph) (hG : G.Nodup) :
    (∃ t : Offer, 3*((k+1:ℕ):ℝ)*B <
      rootedExtCount (sideCoreRoster F root) (sideImageTests F root) G -
        rootedExtCount (sideCoreRoster F root) (sideImageTests F root) (removeOffer G t)) →
    ∃ w : Fin (k+1) × Fin N,
      B ≤ rootedExtCount (sidePinnedRoster F root w.1 w.2) (sideImageTests F root) G := by
  rintro ⟨t,ht⟩
  by_contra! h
  have hP (i : Fin (k+1)) (j : Fin N) (_ : j ∈ truncatedOfferVerts N t) :
      rootedExtCount (sidePinnedRoster F root i j) (sideImageTests F root) G≤B :=
    (h (i,j)).le
  exact (not_lt_of_ge (side_actual_deletion_jump_bound F root G hG t B hB hP)) ht

/-- From the real accepted-cutoff seed spread, all possible next
triangle deletions of this anchored side core have small jump unless
one of the finitely indexed pinned extensions is too large. -/
theorem side_actual_cutoff_jump_tail {k N : ℕ} (F : ForwardSideFan k)
    (I : Finset ℕ) (hI : F.RootCompatible I) (root : ℕ→Fin N)
    (r K : ℕ) (hK : 1+r*(k+4)≤K)
    (M : ℕ) (hM : 3≤M) (hMsize : k+1=M-1)
    (T : Finset Offer) (good : ℕ→Graph→Prop) (n : ℕ) (g : Graph)
    (m₀ delta κ : ℝ) (hN : (1:ℝ)≤N) (hm : 0<m₀-3*(n:ℝ))
    (hδ : 0≤delta) (hκ : 0<κ)
    (hp : (N:ℝ)^(-(1/2:ℝ)+1/(M:ℝ))≤(m₀-3*(n:ℝ))/m₀)
    (hg : ∀ i G,good i G → G.Nodup ∧
      (G.toFinset.card:ℝ)=m₀-3*(i:ℝ) ∧ G.toFinset.Nonempty ∧ (∀ e∈G,e.1<e.2) ∧
      (∀ e∈G,(1-delta)*(κ*(m₀-3*(i:ℝ))^2)≤((trackingWedges T G e).card:ℝ) ∧
        ((trackingWedges T G e).card:ℝ)≤(1+delta)*(κ*(m₀-3*(i:ℝ))^2))) :
    let m := m₀-3*(n:ℝ);
    let p := m/m₀;
    let s := (N:ℝ)^(k+1)*p^F.edges.card;
    let B := s/(N:ℝ)^(1/(M:ℝ));
    let e := 2*delta*(Real.log m₀-Real.log m)+((r*F.edges.card:ℕ):ℝ)/(κ*m^2)+3/m;
    guardedHostMean T good (fun H => if H.Nodup ∧ ∃ t : Offer,
      3*((k+1:ℕ):ℝ)*B <
        rootedExtCount (sideCoreRoster F root) (sideImageTests F root) H -
        rootedExtCount (sideCoreRoster F root) (sideImageTests F root) (removeOffer H t)
      then 1 else 0) n 0 g ≤
      ((k+1:ℕ):ℝ)*(N:ℝ) *
        (Real.exp (((r*F.edges.card:ℕ):ℝ)*e) *
          (((2*(K:ℝ))^(k+1))/(N:ℝ)^(1/(M:ℝ)))^r) := by
  classical
  let m := m₀-3*(n:ℝ)
  let p := m/m₀
  let B := ((N:ℝ)^(k+1)*p^F.edges.card)/(N:ℝ)^(1/(M:ℝ))
  let e := 2*delta*(Real.log m₀-Real.log m)+((r*F.edges.card:ℕ):ℝ)/(κ*m^2)+3/m
  let C := Real.exp (((r*F.edges.card:ℕ):ℝ)*e) *
    (((2*(K:ℝ))^(k+1))/(N:ℝ)^(1/(M:ℝ)))^r
  let P (w : Fin (k+1) × Fin N) (H : Graph) :=
    B≤rootedExtCount (sidePinnedRoster F root w.1 w.2) (sideImageTests F root) H
  let Q (H : Graph) := H.Nodup ∧ ∃ t : Offer,
    3*((k+1:ℕ):ℝ)*B <
      rootedExtCount (sideCoreRoster F root) (sideImageTests F root) H -
      rootedExtCount (sideCoreRoster F root) (sideImageTests F root) (removeOffer H t)
  have hm₀ : 0<m₀ := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hp0 : 0<p := div_pos hm hm₀
  have hB : 0≤B := by positivity
  have hDom (H : Graph) : (if Q H then (1:ℝ) else 0) ≤ if ∃ w,P w H then 1 else 0 := by
    by_cases hQ : Q H
    · have hP : ∃ w,P w H := side_actual_jump_bad_implies_pin F root B hB H hQ.1 hQ.2
      simp [hQ,hP]
    · simp only [hQ,ite_false]
      split <;> norm_num
  change guardedHostMean T good (fun H => if Q H then (1:ℝ) else 0) n 0 g ≤ _*C
  refine (guardedHostMean_mono T good _ _ hDom n 0 g).trans
    ((guardedHostMean_exists_indicator T good P n 0 g).trans ?_)
  calc
    _ ≤ ∑ _ : Fin (k+1) × Fin N, C := Finset.sum_le_sum fun w _ =>
      pinned_side_actual_cutoff_tail F I hI root w.1 w.2 r K hK M hM hMsize
        T good n g m₀ delta κ hN hm hδ hκ hp hg
    _ = _ := by
      rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_prod]
      simp [Nat.cast_add]

end JSP960.BookPrivateCavity

