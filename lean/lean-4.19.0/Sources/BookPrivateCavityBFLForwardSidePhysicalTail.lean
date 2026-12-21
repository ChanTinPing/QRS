module

public import BookPrivateCavityBFLForwardSideGuardedMoment
public import RemovalTerminalLawEarlyTrackingBFLMomentPhysical
@[expose] public section

namespace JSP960.BookPrivateCavity
open JSP960.RemovalTerminalLaw JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
open scoped BigOperators

/-- Fully physical side-pin tail on the same common true accepted-prefix
guard, no pin-spread or link-mixing hypothesis beyond that guard. -/
theorem pinned_side_actual_cutoff_tail {k N : ℕ} (F : ForwardSideFan k)
    (I : Finset ℕ) (hI : F.RootCompatible I) (root : ℕ→Fin N)
    (pin : Fin (k+1)) (tip : Fin N) (r K : ℕ) (hK : 1+r*(k+4)≤K)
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
    guardedHostMean T good
      (fun H => if B≤rootedExtCount (sidePinnedRoster F root pin tip) (sideImageTests F root) H
        then 1 else 0) n 0 g ≤
      Real.exp (((r*F.edges.card:ℕ):ℝ)*e) * (((2*(K:ℝ))^(k+1))/(N:ℝ)^(1/(M:ℝ)))^r := by
  let m := m₀-3*(n:ℝ)
  let p := m/m₀
  let s := (N:ℝ)^(k+1)*p^F.edges.card
  let a := (N:ℝ)^(1/(M:ℝ))
  let B := s/a
  let e := 2*delta*(Real.log m₀-Real.log m)+((r*F.edges.card:ℕ):ℝ)/(κ*m^2)+3/m
  let C := Real.exp (((r*F.edges.card:ℕ):ℝ)*e)
  have hmp : 0<m := hm
  have hm₀ : 0<m₀ := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hp0 : 0<p := div_pos hmp hm₀
  have hp1 : p≤1 := (div_le_iff₀ hm₀).mpr (by dsimp [m]; linarith [Nat.cast_nonneg (α:=ℝ) n])
  have ha0 : 0<a := Real.rpow_pos_of_pos (by linarith) _
  have hs0 : 0<s := by positivity
  have hB0 : 0<B := div_pos hs0 ha0
  have hExp : 0≤C := Real.exp_nonneg _
  have H := pinned_side_guarded_tail F I hI root pin tip r K hK M hM hMsize
    T good n 0 g p C B hN hExp hB0 hp hp1 ?_
  · refine H.trans_eq ?_
    change C*((2*(K:ℝ))^(k+1)*(s/(N:ℝ)^(2/(M:ℝ)))/B)^r =
      C*(((2*(K:ℝ))^(k+1))/a)^r
    have hPow : (N:ℝ)^(2/(M:ℝ)) = a^2 := by
      unfold a
      rw [← Real.rpow_natCast,← Real.rpow_mul (show (0:ℝ)≤N by linarith)]
      congr 1
      push_cast
      ring
    rw [hPow]
    unfold B
    congr 2
    field_simp [ha0.ne',hs0.ne']

  · intro W hw hV
    apply guarded_union_spread_uniform_size T (Finset.range N) good g m₀ delta κ n _ hm hδ hκ hg W hw
    intro ed he
    obtain ⟨hs,hb⟩ := hV ed he
    exact ⟨hs,Finset.mem_range.mpr (hs.trans hb),Finset.mem_range.mpr hb⟩

end JSP960.BookPrivateCavity

