module

public import BookPrivateCavityBFLSignedInitial
public import BookPrivateCavityBFLSharedRows
@[expose] public section

namespace JSP960.BookPrivateCavity
open Filter Real Asymptotics JSP960.RemovalTerminalLaw JSP960.RemovalProcess JSP960.TerminalInvariants
open scoped Topology BigOperators

def sharedBFLNoiseStop (N M : ℕ) (γ a η ηD ηS ε : ℝ) (z : TrackingState) : Prop :=
  ¬sharedBFLBeforeStrips N M γ z.index z.graph ∨ sharedBFLAllAuxBad N M γ a η ηD ηS ε z

theorem eventually_sharedBFL_width (M : ℕ) (hM : 3≤M)
    (hMcut : 1/(M:ℝ)≤1/10000000000) {γ : ℝ} (hγ : 0<γ) :
    ∀ᶠ N : ℕ in atTop, ∀ i≤sharedBFLH N,∀ w, BFLBoundedWord M w →
      sharedBFLζ N M γ i*(w.length:ℝ)*(3:ℝ)^(3*M)≤1/512 := by
  let C : ℝ := ((3*M:ℕ):ℝ)*(3:ℝ)^(3*M)
  have H := ((tendsto_rpow_neg_atTop hγ).mul_const C).eventually
    (eventually_le_nhds (show 0*C<(1:ℝ)/512 by norm_num))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually H,eventually_ge_atTop (12:ℕ)]
    with N hHN hN i hi w hw
  have hh := (sharedBFL_zeta_bound (γ:=γ) hN hi hMcut)
  have hL : (w.length:ℝ)≤((3*M:ℕ):ℝ) := by
    exact_mod_cast ((BFLBoundedWord_length_le M hM hw).trans (Nat.sub_le _ _))
  calc
    _ ≤ (N:ℝ)^(-γ)*((3*M:ℕ):ℝ)*(3:ℝ)^(3*M) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul hh.2 hL (Nat.cast_nonneg _) (by positivity)) (by positivity)
    _ = (N:ℝ)^(-γ)*C := by dsimp [C]; ring
    _ ≤ _ := hHN

set_option maxHeartbeats 1900000 in
theorem eventually_sharedBFL_physical_word_guard
    (M : ℕ) (hM : 3≤M) (hMcut : 1/(M:ℝ)≤1/10000000000)
    {γ a η ηD ηS ε : ℝ} (hγ : 0<γ) :
    ∀ᶠ N : ℕ in atTop,
      ∀ (w : List LadderLetter), BFLBoundedWord M w →
      ∀ (a₀ b₀ : Fin N),a₀≠b₀ →
      ∀ z : TrackingState, ¬sharedBFLNoiseStop N M γ a η ηD ηS ε z →
      let t := bflWordState w
      let ht := bflWordState_good w
      (bflRootedCopies t ht.1 N a₀ b₀ z.graph:ℝ)≤2*bflNoiseScale t N (N.choose 2:ℝ) z.index ∧
      ∀ (pin : Fin (t.last+1)) (tip : Fin N), 1<pin.val →
        rootedExtCount (bflNoisePinRoster t ht a₀ b₀ pin tip) (bflTestEdges t) z.graph≤
          bflNoisePinCap t N (N.choose 2:ℝ) ε z.index := by
  have HW := eventually_sharedBFL_width M hM hMcut hγ
  filter_upwards [HW,eventually_ge_atTop (12:ℕ)] with N HWN hN w hw a₀ b₀ hab z hStop
  dsimp only
  have hG : sharedBFLBeforeStrips N M γ z.index z.graph := Classical.not_not.mp (fun hn => hStop (Or.inl hn))
  have hP : ¬sharedBFLPinsBad N M ε z := fun hp => hStop (Or.inr
    (Or.inr (Or.inr (Or.inr ⟨hG,hp⟩))))
  have hx : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hp : 0<sharedBFLp N z.index := (Real.rpow_pos_of_pos hx _).trans_le
    (sharedBFL_density_ceil hN hG.1 hMcut)
  have hζ := (sharedBFL_zeta_bound (γ:=γ) hN hG.1 hMcut).1
  have hRat := bflRole_actual_count_ratios_before_exit hM (sharedBFLp N)
    (sharedBFLζ N M γ) z a₀ b₀ hab w hw hp hζ (HWN z.index hG.1 w hw)
    ((sharedBFLBeforeStrips_iff N M γ z).mp hG).2.2
  dsimp only at hRat
  refine ⟨hRat.2.1.trans ?_,?_⟩
  · have hh : 0≤bflNoiseScale (bflWordState w) N (N.choose 2:ℝ) z.index :=
      (bflTemplateScale_pos _ _ hx hp _).le
    exact mul_le_mul_of_nonneg_right (by norm_num) hh
  · intro pin tip hpin
    obtain ⟨t,ht⟩ := ladderWordAllowed_constructor w hw.1
    have hT := bflWordState_of_actual w t ht
    have H := sharedBFL_pin_box z w t ht (BFLBoundedWord_length_le M hM hw)
      ((ladderRun_good_count _ _ _ (show LadderGood emptyLadder by simp [emptyLadder,LadderGood]) ht).1)
      (hT ▸ sharedBFL_word_incoming w) (hT ▸ bflWordState_no_root_edge w)
      hG.1 hP a₀ b₀
    -- Dependent transport of the pinned label is definitional up to the word state.
    cases hT
    exact (H pin tip hpin).le

end JSP960.BookPrivateCavity

