module

public import BookPrivateCavityBFLForwardSideCells
@[expose] public section

namespace JSP960.BookPrivateCavity
open JSP960.RemovalTerminalLaw JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
open scoped BigOperators

theorem ForwardSideFan.edges_distinct_endpoints {k : ℕ} (F : ForwardSideFan k)
    (e : Edge) (he : e∈F.edges) : e.1≠e.2 := by
  have hN (a b : ℕ) (h : a≠b) : (edge a b).1≠(edge a b).2 := by
    rcases lt_or_gt_of_ne h with h|h
    · simpa [edge_of_le h.le] using h.ne
    · rw [edge_comm a b]; simpa [edge_of_le h.le] using h.ne
  rcases Finset.mem_union.mp he with h | h
  · rcases Finset.mem_union.mp h with h | h
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      exact hN _ _ (F.free_ne_hub i).symm
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      apply hN
      unfold ForwardSideFan.predecessor
      split
      · exact (F.free_ne_left i).symm
      · rename_i hi
        intro h
        have hh := congrArg Fin.val (F.label.injective h)
        change i.val-1=i.val at hh
        have hp : 0 < i.val := by
          apply Nat.pos_of_ne_zero
          intro hz
          exact hi (show i=(0:Fin (k+1)) from Fin.ext hz)
        omega
  · obtain rfl := Finset.mem_singleton.mp h
    exact hN _ _ (F.free_ne_right (Fin.last k))

theorem sideImageTests_sorted_bounded {k N : ℕ} (F : ForwardSideFan k) (root : ℕ→Fin N)
    (pin : Fin (k+1)) (tip : Fin N)
    (f : Fin (k+1) → Fin N) (hf : f ∈ sidePinnedRoster F root pin tip) :
    ∀ e∈sideImageTests F root f, e.1<e.2 ∧ e.2<N := by
  classical
  have hf' := hf
  simp only [sidePinnedRoster,Finset.mem_filter,Finset.mem_univ,true_and] at hf'
  intro e he
  obtain ⟨e',he',rfl⟩ := Finset.mem_image.mp he
  have hEnd := F.edge_endpoints _ he'
  have hNe := F.edges_distinct_endpoints _ he'
  let a := sideAssignment F root f e'.1
  let b := sideAssignment F root f e'.2
  have hA : a.val ≠ b.val := fun h => hNe (hf'.2 hEnd.1 hEnd.2 h)
  change min a.val b.val < max a.val b.val ∧ max a.val b.val < N
  refine ⟨?_,max_lt a.isLt b.isLt⟩
  rcases lt_or_gt_of_ne hA with h|h
  · rw [min_eq_left h.le,max_eq_right h.le]
    exact h
  · rw [min_eq_right h.le,max_eq_left h.le]
    exact h


/-- High moment of the genuinely pinned side extension under the
actual common seed-spread law. The only probability input is the
spread inequality for bounded, physically sorted resource unions. -/
theorem pinned_side_guarded_moment {k N : ℕ} (F : ForwardSideFan k)
    (I : Finset ℕ) (hI : F.RootCompatible I) (root : ℕ→Fin N)
    (pin : Fin (k+1)) (tip : Fin N) (r K : ℕ) (hK : 1+r*(k+4)≤K)
    (M : ℕ) (hM : 3≤M) (hMsize : k+1=M-1)
    (T : Finset Offer) (good : ℕ→Graph→Prop) (n i : ℕ) (g : Graph)
    (p C : ℝ) (hN : (1:ℝ)≤N) (hC : 0≤C)
    (hp : (N:ℝ)^(-(1/2:ℝ)+1/(M:ℝ))≤p) (hp1 : p≤1)
    (hspread : ∀ W : Finset Edge,W.card≤r*F.edges.card →
        (∀ e∈W,e.1<e.2 ∧ e.2<N) →
        guardedSeedSurvival T W good n i g≤C*p^W.card) :
    guardedHostMean T good
      (fun H => rootedExtCount (sidePinnedRoster F root pin tip) (sideImageTests F root) H ^ r)
      n i g ≤
      C*((2*(K:ℝ))^(k+1)*(((N:ℝ)^(k+1)*p^F.edges.card)/(N:ℝ)^(2/(M:ℝ))))^r := by
  classical
  let A := sidePinnedRoster F root pin tip
  let S := sideImageTests F root
  let ok (W : Finset Edge) := ∀ e∈W,e.1<e.2 ∧ e.2<N
  have hp0 := (Real.rpow_pos_of_pos (by linarith : (0:ℝ)<N) (-(1/2:ℝ)+1/(M:ℝ))).le.trans hp
  have hN' (f : Fin (k+1)→Fin N) (_ : f ∈ A) : (S f).card≤F.edges.card :=
    Finset.card_image_le
  have hh := guardedSeedMomentSum_from_valid_spread A S T good n i g p C
    (r*F.edges.card) F.edges.card hN' ok (by
      intro W hw f hf e he
      rcases Finset.mem_union.mp he with h | h
      · exact hw e h
      · exact sideImageTests_sorted_bounded F root pin tip f hf e h)
    hspread r ∅ (by simp) (by simp [ok])
  rw [guardedSeedMomentSum_empty,Finset.card_empty,pow_zero,mul_one] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left
    (pinned_side_attach_iterate F I hI root pin tip r K hK M hM hMsize p hN hp hp1) hC)

theorem pinned_side_guarded_tail {k N : ℕ} (F : ForwardSideFan k)
    (I : Finset ℕ) (hI : F.RootCompatible I) (root : ℕ→Fin N)
    (pin : Fin (k+1)) (tip : Fin N) (r K : ℕ) (hK : 1+r*(k+4)≤K)
    (M : ℕ) (hM : 3≤M) (hMsize : k+1=M-1)
    (T : Finset Offer) (good : ℕ→Graph→Prop) (n i : ℕ) (g : Graph)
    (p C B : ℝ) (hN : (1:ℝ)≤N) (hC : 0≤C) (hB : 0<B)
    (hp : (N:ℝ)^(-(1/2:ℝ)+1/(M:ℝ))≤p) (hp1 : p≤1)
    (hspread : ∀ W : Finset Edge,W.card≤r*F.edges.card →
        (∀ e∈W,e.1<e.2 ∧ e.2<N) →
        guardedSeedSurvival T W good n i g≤C*p^W.card) :
    guardedHostMean T good
      (fun H => if B≤rootedExtCount (sidePinnedRoster F root pin tip) (sideImageTests F root) H
        then 1 else 0) n i g ≤
      C*(((2*(K:ℝ))^(k+1)*(((N:ℝ)^(k+1)*p^F.edges.card)/(N:ℝ)^(2/(M:ℝ))))/B)^r := by
  classical
  let A := sidePinnedRoster F root pin tip
  let S := sideImageTests F root
  let F₀ := fun H : Graph => if B≤rootedExtCount A S H then (1:ℝ) else 0
  let J := fun H : Graph => rootedExtCount A S H ^ r
  have hm (H : Graph) : F₀ H≤(B^r)⁻¹*J H := by
    have hJ : 0≤rootedExtCount A S H := Nat.cast_nonneg _
    unfold F₀
    split
    · rename_i h
      rw [← div_eq_inv_mul,le_div_iff₀ (pow_pos hB _),one_mul]
      exact pow_le_pow_left₀ hB.le h _
    · unfold J
      positivity
  have hh := guardedHostMean_mono T good F₀ (fun H => (B^r)⁻¹*J H) hm n i g
  rw [guardedHostMean_mul] at hh
  refine hh.trans ?_
  convert mul_le_mul_of_nonneg_left
    (pinned_side_guarded_moment F I hI root pin tip r K hK M hM hMsize T good n i g p C
      hN hC hp hp1 hspread) (inv_nonneg.mpr (pow_nonneg hB.le r)) using 1
  rw [div_pow]
  ring

end JSP960.BookPrivateCavity

