module

public import BookPrivateCavityBFLForwardNoiseAllRoots
public import RemovalTerminalLawEarlyTrackingBFLRoleComplete
@[expose] public section

namespace JSP960.BookPrivateCavity
open JSP960.RemovalTerminalLaw JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
open Filter Real
open scoped Topology

private theorem bflNoise_step_append_shape (s t : LadderState) (c : LadderLetter)
    (hs : LadderGood s) (h : ladderStep s c=some t) :
    ∃ v : Option ℕ, t=ladderAppend s v ∧ ∀ x∈v,x<s.last := by
  cases c with
  | escape =>
    simp only [ladderStep,Option.some.injEq] at h
    exact ⟨none,h.symm,by simp⟩
  | one =>
    simp only [ladderStep,Option.some.injEq] at h
    refine ⟨some (s.last-1),h.symm,?_⟩
    have hs' := hs.1
    intro x hx
    simp only [Option.mem_def,Option.some.injEq] at hx
    omega
  | zero =>
    change (if 3≤s.last then s.other.map (fun x => ladderAppend s (some x)) else none)=some t at h
    split at h
    · cases ho : s.other with
      | none => simp [ho] at h
      | some v =>
        simp [ho] at h
        exact ⟨some v,h.symm,fun x hx => hs.2.2 x (ho.symm ▸ hx)⟩
    · simp at h

private theorem bflNoise_descFactorial_cons (n k : ℕ) :
    n*((n-1).descFactorial k)=n.descFactorial (k+1) := by
  cases n with
  | zero => simp
  | succ n => rw [Nat.succ_descFactorial_succ]; rfl

/-- Exact complete-host count for any chronological ladder append
sequence, including escape letters. -/
theorem bflNoise_complete_word_from {N : ℕ} (s t : LadderState) (w : List LadderLetter)
    (hs : LadderGood s) (h : ladderRun s w=some t) (a b : Fin N) (g : Graph)
    (hG : ∀ u v : Fin N,u≠v → canonicalEdge u.val v.val∈g) :
    (ladderLiveRoster t (ladderRun_good_count _ _ _ hs h).1.1 N a b g).card =
      (ladderLiveRoster s hs.1 N a b g).card*(N-(s.last+1)).descFactorial w.length := by
  induction w generalizing s with
  | nil =>
    simp only [ladderRun,Option.some.injEq] at h
    subst t
    simp
  | cons c w ih =>
    cases hstep : ladderStep s c with
    | none => simp [ladderRun,hstep] at h
    | some u =>
      have hu := (ladderStep_good_count _ _ _ hs hstep).1
      have ht : ladderRun u w=some t := by simpa [ladderRun,hstep] using h
      rw [ih u hu ht]
      obtain ⟨v,rfl,hv⟩ := bflNoise_step_append_shape s u c hs hstep
      rw [bflRole_complete_append_exact s g v a b hs hv hG, List.length_cons,mul_assoc]
      have hL : N-((ladderAppend s v).last+1)=N-(s.last+1)-1 := by
        change N-(s.last+1+1)=_
        omega
      rw [hL,bflNoise_descFactorial_cons]

theorem bflNoise_complete_word_exact {N : ℕ} (s : LadderState) (w : List LadderLetter)
    (h : ladderRun emptyLadder w=some s) (a b : Fin N) (hab : a≠b) (g : Graph)
    (hG : ∀ u v : Fin N,u≠v → canonicalEdge u.val v.val∈g) :
    bflRootedCopies s (ladderRun_good_count _ _ _ (by simp [emptyLadder,LadderGood]) h).1.1 N a b g =
      (N-2).descFactorial (s.last-1) := by
  have h0 : LadderGood emptyLadder := by simp [emptyLadder,LadderGood]
  have H := bflNoise_complete_word_from emptyLadder s w h0 h a b g hG
  have hL := (ladderRun_good_count _ _ _ h0 h).2.1
  change s.last=1+w.length at hL
  change bflRootedCopies s _ N a b g = (N-2).descFactorial (s.last-1)
  change bflRootedCopies s _ N a b g = bflRootedCopies emptyLadder _ N a b g *
    (N-2).descFactorial w.length at H
  rw [bflRole_empty_count a b hab g,one_mul] at H
  simpa [hL] using H

/-- Uniform finite O(1/N) initial ladder count deficit in a complete
graph. This is eventually negligible in both signed orientations
against the moving barrier. -/
theorem bflNoise_initial_relative_deficit {N v : ℕ} (hv : v+2≤N) :
    |(((N-2).descFactorial v:ℕ):ℝ)/(N:ℝ)^v-1|≤
      (v:ℝ)*((v+2:ℕ):ℝ)/(N:ℝ) := by
  have hNn : 0<N := by omega
  have hN : (0:ℝ)<N := by exact_mod_cast hNn
  have hB : (0:ℝ)<(N:ℝ)^v := pow_pos hN _
  have hl := (Nat.pow_le_pow_left (show N-2-v≤N-2+1-v by omega) v).trans
    (Nat.pow_sub_le_descFactorial (N-2) v)
  have hu := (Nat.descFactorial_le_pow (N-2) v).trans (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
  have hJ : (((N-2).descFactorial v:ℕ):ℝ)/(N:ℝ)^v≤1 :=
    (div_le_one₀ hB).mpr (by exact_mod_cast hu)
  have hLow : ((N:ℝ)-((v+2:ℕ):ℝ))^v≤((N-2).descFactorial v:ℝ) := by
    have H : (((N-2-v:ℕ):ℝ))^v≤((N-2).descFactorial v:ℝ) := by exact_mod_cast hl
    rw [Nat.cast_sub (show v≤N-2 by omega),Nat.cast_sub (show 2≤N by omega)] at H
    push_cast
    convert H using 2; ring
  let r := 1-((v+2:ℕ):ℝ)/(N:ℝ)
  have hv' : ((v+2:ℕ):ℝ)≤N := by exact_mod_cast hv
  have hr : 0≤r := sub_nonneg.mpr ((div_le_one₀ hN).mpr hv')
  have hr1 : r≤1 := sub_le_self _ (by positivity)
  have hL : r^v≤(((N-2).descFactorial v:ℕ):ℝ)/(N:ℝ)^v := by
    apply (le_div_iff₀ hB).mpr
    rw [← mul_pow,show r*(N:ℝ)=(N:ℝ)-((v+2:ℕ):ℝ) by unfold r; field_simp]
    exact hLow
  rw [abs_of_nonpos (sub_nonpos.mpr hJ)]
  have hB' := (bflNoise_bernoulli v hr hr1).trans hL
  change _≤_
  unfold r at hB'
  rw [show 1-(1-((v+2:ℕ):ℝ)/(N:ℝ))=((v+2:ℕ):ℝ)/(N:ℝ) by ring] at hB'
  rw [mul_div_assoc]
  linarith only [hB']

set_option maxHeartbeats 1600000 in
/-- The moving signed score starts strictly below any fixed positive
critical-strip entrance, on the actual complete initial graph. -/
theorem eventually_bflNoise_initial_score_abs (s t : LadderState) (w v : List LadderLetter)
    (hS : ladderRun emptyLadder w=some s) (hT : ladderRun emptyLadder v=some t) (M : ℕ)
    (γ lo : ℝ) (hγ : γ<1/2+1/(M:ℝ)) (hlo : 0<lo) :
    ∀ᶠ N : ℕ in atTop, ∀ (a b : Fin N), a≠b →
    ∀ (m₀ : ℝ), 0<m₀ →
    ∀ z : TrackingState, z.index=0 →
      (∀ u v : Fin N,u≠v → canonicalEdge u.val v.val∈z.graph) →
      |bflNoiseScore s t (ladderRun_good_count _ _ _ (by simp [emptyLadder,LadderGood]) hS).1
        (ladderRun_good_count _ _ _ (by simp [emptyLadder,LadderGood]) hT).1 a b M γ m₀ z|<lo := by
  let b₀ := 1/2+1/(M:ℝ)-γ
  let C := ((s.last-1:ℕ):ℝ)*((s.last-1+2:ℕ):ℝ) +
    ((t.last-1:ℕ):ℝ)*((t.last-1+2:ℕ):ℝ)
  have hb : 0<b₀ := sub_pos.mpr hγ
  have hTend := ((tendsto_const_nhds.mul (tendsto_rpow_neg_atTop hb) :
    Tendsto (fun N : ℝ => C*N^(-b₀)) atTop (𝓝 (C*0)))).eventually
      (eventually_lt_nhds (show C*0<lo by simpa using hlo))
  filter_upwards [eventually_ge_atTop (max (s.last-1+2) (t.last-1+2)),
    tendsto_natCast_atTop_atTop.eventually hTend] with N hN hA
  intro a b hab m₀ hm₀ z hz hG
  have hN0 : (0:ℝ)<N := by exact_mod_cast (show 0<N by have H:=a.isLt; omega)
  have hZ : bflNoiseDensity m₀ z.index=1 := by simp [bflNoiseDensity,hz,hm₀.ne']
  have hζ : bflNoiseZeta N M γ m₀ z.index=(N:ℝ)^(-γ+(-(1/2:ℝ)+1/(M:ℝ))) := by
    unfold bflNoiseZeta
    rw [hZ,div_one,← Real.rpow_add hN0]
  have hζp : 0<bflNoiseZeta N M γ m₀ z.index := hζ ▸ Real.rpow_pos_of_pos hN0 _ 
  unfold bflNoiseScore
  simp_rw [show ∀ u : LadderState,bflNoiseScale u N m₀ z.index=(N:ℝ)^(u.last-1) by
    intro u; simp [bflNoiseScale,hZ]]
  rw [bflNoise_complete_word_exact s w hS a b hab z.graph hG,
    bflNoise_complete_word_exact t v hT a b hab z.graph hG]
  let A := (((N-2).descFactorial (s.last-1):ℕ):ℝ)/(N:ℝ)^(s.last-1)
  let B := (((N-2).descFactorial (t.last-1):ℕ):ℝ)/(N:ℝ)^(t.last-1)
  let ζ := bflNoiseZeta N M γ m₀ z.index
  change |_/(ζ*_)-_/(ζ*_)|<lo
  rw [show (((N-2).descFactorial (s.last-1):ℕ):ℝ)/(ζ*(N:ℝ)^(s.last-1))-
      (((N-2).descFactorial (t.last-1):ℕ):ℝ)/(ζ*(N:ℝ)^(t.last-1)) =
      ((A-1)-(B-1))/ζ by unfold A B; ring, abs_div, abs_of_pos hζp]
  have hAS := bflNoise_initial_relative_deficit ((le_max_left ..).trans hN)
  have hBT := bflNoise_initial_relative_deficit ((le_max_right ..).trans hN)
  change |A-1|≤_ at hAS
  change |B-1|≤_ at hBT
  have hAB : |(A-1)-(B-1)|≤C/(N:ℝ) := by
    exact (abs_sub _ _).trans ((add_le_add hAS hBT).trans_eq (by unfold C; ring))
  have H := div_le_div_of_nonneg_right hAB hζp.le
  have hh : C/(N:ℝ)/ζ=C*(N:ℝ)^(-b₀) := by
    unfold ζ
    rw [hζ,div_div]
    nth_rw 1 [← Real.rpow_one (N:ℝ)]
    rw [← Real.rpow_add hN0,div_eq_mul_inv,← Real.rpow_neg hN0.le]
    congr 2
    unfold b₀
    ring
  rw [hh] at H
  exact H.trans_lt hA

end JSP960.BookPrivateCavity

