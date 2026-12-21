module

public import RemovalTerminalLawEarlyTracking
@[expose] public section

/-! Finite-horizon stopped Bennett inequality for the actual ordinary chain. -/
namespace JSP960.RemovalTerminalLaw

open TerminalInvariants RemovalProcess
open scoped BigOperators

/-- One common state records the real graph and the accumulators for all
    vertex pairs; the selected triangle is shared across all coordinates. -/
structure TrackingState where
  graph : Graph
  index : ℕ
  centered : Edge → ℝ
  compensator : Edge → ℝ

noncomputable def trackedLoss (T : Finset Offer) (g : Graph) (e : Edge) (u : Offer) : ℝ :=
  (allPairKilled T g e u).card

noncomputable def trackedDrift (T : Finset Offer) (g : Graph) (F : Finset Edge) (e : Edge) : ℝ :=
  (∑ u ∈ ordinaryChoices T g F, trackedLoss T g e u) / (ordinaryChoices T g F).card

noncomputable def trackingNext (T : Finset Offer) (F : Finset Edge)
    (s : TrackingState) (u : Offer) : TrackingState :=
  ⟨removeOffer s.graph u, s.index+1,
    fun e => s.centered e + (trackedLoss T s.graph e u - trackedDrift T s.graph F e),
    fun e => s.compensator e + trackedDrift T s.graph F e⟩

/-- Exact finite expectation under current-uniform chronological deletion;
    one can stop on any history predicate determined by the accumulated
    state. At exhaustion or at the stop the process freezes. -/
noncomputable def trackingExpect (T : Finset Offer) (F : Finset Edge)
    (stop : TrackingState → Prop) (f : TrackingState → ℝ) :
    ℕ → TrackingState → ℝ := by
  classical
  exact fun n => Nat.rec f (fun _ rec s =>
    if stop s ∨ ¬(ordinaryChoices T s.graph F).Nonempty then f s
    else (∑ u ∈ ordinaryChoices T s.graph F, rec (trackingNext T F s u)) /
      (ordinaryChoices T s.graph F).card) n

theorem trackingExpect_zero (T : Finset Offer) (F : Finset Edge)
    (stop : TrackingState → Prop) (f : TrackingState → ℝ) (s : TrackingState) :
    trackingExpect T F stop f 0 s = f s := rfl

theorem trackingExpect_stop (T : Finset Offer) (F : Finset Edge)
    (stop : TrackingState → Prop) (f : TrackingState → ℝ) (n : ℕ) (s : TrackingState)
    (hs : stop s ∨ ¬(ordinaryChoices T s.graph F).Nonempty) :
    trackingExpect T F stop f (n+1) s = f s := by simp only [trackingExpect, ite_eq_left hs]

theorem trackingExpect_go (T : Finset Offer) (F : Finset Edge)
    (stop : TrackingState → Prop) (f : TrackingState → ℝ) (n : ℕ) (s : TrackingState)
    (hs : ¬stop s) (ha : (ordinaryChoices T s.graph F).Nonempty) :
    trackingExpect T F stop f (n+1) s =
      (∑ u ∈ ordinaryChoices T s.graph F,
        trackingExpect T F stop f n (trackingNext T F s u)) /
      (ordinaryChoices T s.graph F).card := by simp [trackingExpect, hs, ha]

theorem trackingExpect_mono (T : Finset Offer) (F : Finset Edge)
    (stop : TrackingState → Prop) (f g : TrackingState → ℝ) (hfg : ∀ s, f s ≤ g s)
    (n : ℕ) (s : TrackingState) :
    trackingExpect T F stop f n s ≤ trackingExpect T F stop g n s := by
  classical
  induction n generalizing s with
  | zero => exact hfg s
  | succ n ih =>
    by_cases h : stop s ∨ ¬(ordinaryChoices T s.graph F).Nonempty
    · simpa only [trackingExpect_stop T F stop _ _ _ h] using hfg s
    · push Not at h
      rw [trackingExpect_go T F stop _ _ _ h.1 h.2, trackingExpect_go T F stop _ _ _ h.1 h.2]
      exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun u _ => ih _) (Nat.cast_nonneg _)

theorem trackingExpect_scale (T : Finset Offer) (F : Finset Edge)
    (stop : TrackingState → Prop) (c : ℝ) (f : TrackingState → ℝ) (n : ℕ) (s : TrackingState) :
    trackingExpect T F stop (fun z => c * f z) n s =
      c * trackingExpect T F stop f n s := by
  classical
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    by_cases h : stop s ∨ ¬(ordinaryChoices T s.graph F).Nonempty
    · simp only [trackingExpect_stop T F stop _ _ _ h]
    · push Not at h
      rw [trackingExpect_go T F stop _ _ _ h.1 h.2, trackingExpect_go T F stop _ _ _ h.1 h.2]
      simp_rw [ih]
      rw [← Finset.mul_sum, mul_div_assoc]

noncomputable def trackedPsi (θ : ℝ) : ℝ := (Real.exp (3*θ) - 1) / 3 - θ

noncomputable def trackingPotential (θ : ℝ) (e : Edge) (s : TrackingState) : ℝ :=
  Real.exp (θ * s.centered e - trackedPsi θ * s.compensator e)

theorem trackedPsi_nonneg (θ : ℝ) : 0 ≤ trackedPsi θ := by
  have h := Real.add_one_le_exp (3*θ)
  dsimp [trackedPsi]
  linarith

/-- Conditional MGF inequality after inserting the real state update. -/
theorem trackingPotential_one_step (T : Finset Offer) (F : Finset Edge)
    (s : TrackingState) (e : Edge) (θ : ℝ) (ha : (ordinaryChoices T s.graph F).Nonempty) :
    (∑ u ∈ ordinaryChoices T s.graph F, trackingPotential θ e (trackingNext T F s u)) /
      (ordinaryChoices T s.graph F).card ≤ trackingPotential θ e s := by
  let A := ordinaryChoices T s.graph F
  let d := trackedDrift T s.graph F e
  let ψ := trackedPsi θ
  let V := trackingPotential θ e s
  have hf (u : Offer) :
      trackingPotential θ e (trackingNext T F s u) =
        (V * Real.exp (-ψ*d)) * Real.exp (θ * (trackedLoss T s.graph e u - d)) := by
    dsimp [trackingPotential,trackingNext,V,d,ψ]
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have h := allPair_conditional_mgf T s.graph F e ha θ
  have hM : (∑ u ∈ A, Real.exp (θ * (trackedLoss T s.graph e u - d))) / A.card ≤
      Real.exp (ψ*d) := by
    simpa only [trackedLoss, trackedDrift, trackedPsi, mul_comm θ 3, d, ψ, A] using h
  simp only [hf]
  rw [← Finset.mul_sum, mul_div_assoc]
  have hh := mul_le_mul_of_nonneg_left hM
    (mul_nonneg (Real.exp_nonneg (θ*s.centered e-ψ*s.compensator e)) (Real.exp_nonneg (-ψ*d)))
  calc
    _ ≤ (V * Real.exp (-ψ*d)) * Real.exp (ψ*d) := hh
    _ = V := by
      rw [mul_assoc, ← Real.exp_add, show -ψ*d+ψ*d=0 by ring, Real.exp_zero, mul_one]

/-- The normalized all-pair exponential supermartingale bound through
    every finite horizon and every state-determined stop. -/
theorem trackingPotential_stopped (T : Finset Offer) (F : Finset Edge)
    (stop : TrackingState → Prop) (e : Edge) (θ : ℝ) (n : ℕ) (s : TrackingState) :
    trackingExpect T F stop (trackingPotential θ e) n s ≤ trackingPotential θ e s := by
  classical
  induction n generalizing s with
  | zero => exact le_rfl
  | succ n ih =>
    by_cases h : stop s ∨ ¬(ordinaryChoices T s.graph F).Nonempty
    · rw [trackingExpect_stop T F stop _ _ _ h]
    · push Not at h
      rw [trackingExpect_go T F stop _ _ _ h.1 h.2]
      exact (div_le_div_of_nonneg_right (Finset.sum_le_sum fun u _ => ih _)
        (Nat.cast_nonneg _)).trans (trackingPotential_one_step T F s e θ h.2)


noncomputable def trackingBit (P : TrackingState → Prop) (s : TrackingState) : ℝ := by
  classical
  exact if P s then 1 else 0

/-- Probability of hitting P at any point of the finite real chain,
    up to and including the state where the outside guard stops. -/
noncomputable def trackingHit (T : Finset Offer) (F : Finset Edge)
    (stop hit : TrackingState → Prop) (n : ℕ) (s : TrackingState) : ℝ :=
  trackingExpect T F (fun z => stop z ∨ hit z) (trackingBit hit) n s

theorem trackingHit_now (T : Finset Offer) (F : Finset Edge) (stop P : TrackingState → Prop)
    (n : ℕ) (s : TrackingState) (h : P s) : trackingHit T F stop P n s = 1 := by
  cases n with
  | zero => simp [trackingHit, trackingExpect_zero, trackingBit, h]
  | succ k =>
    rw [trackingHit, trackingExpect_stop T F _ _ k s (Or.inl (Or.inr h))]
    simp [trackingBit,h]

theorem trackingHit_stop (T : Finset Offer) (F : Finset Edge) (stop P : TrackingState → Prop)
    (n : ℕ) (s : TrackingState) (h : ¬P s)
    (hs : stop s ∨ ¬(ordinaryChoices T s.graph F).Nonempty) :
    trackingHit T F stop P n s = 0 := by
  cases n with
  | zero => simp [trackingHit, trackingExpect_zero, trackingBit, h]
  | succ k =>
    have hh : (stop s ∨ P s) ∨ ¬(ordinaryChoices T s.graph F).Nonempty := by tauto
    rw [trackingHit, trackingExpect_stop T F _ _ k s hh]
    simp [trackingBit,h]

theorem trackingHit_go (T : Finset Offer) (F : Finset Edge) (stop P : TrackingState → Prop)
    (n : ℕ) (s : TrackingState) (hh : ¬P s) (hs : ¬stop s)
    (ha : (ordinaryChoices T s.graph F).Nonempty) :
    trackingHit T F stop P (n+1) s =
      (∑ u ∈ ordinaryChoices T s.graph F, trackingHit T F stop P n (trackingNext T F s u)) /
        (ordinaryChoices T s.graph F).card :=
  trackingExpect_go T F _ _ _ _ (by tauto) ha

theorem trackingHit_nonneg (T : Finset Offer) (F : Finset Edge) (stop P : TrackingState → Prop)
    (n : ℕ) (s : TrackingState) : 0 ≤ trackingHit T F stop P n s := by
  classical
  have hh := trackingExpect_mono T F (fun z => stop z ∨ P z) (fun _ => 0 * 1)
    (trackingBit P) (fun z => by by_cases h : P z <;> simp [trackingBit,h]) n s
  rw [trackingExpect_scale] at hh
  simpa [trackingHit] using hh

/-- Bennett bound on any crossing through the finite horizon, stopped on
    the first crossing. It pays the compensated observed loss, not the
    raw number of steps or an independent-increment assumption. -/
theorem trackingHit_bennett (T : Finset Offer) (F : Finset Edge)
    (stop : TrackingState → Prop) (e : Edge) (θ a v : ℝ) (n : ℕ) (s : TrackingState) :
    trackingHit T F stop (fun z => a ≤ θ*z.centered e ∧ z.compensator e ≤ v) n s ≤
      Real.exp (-a + trackedPsi θ*v) * trackingPotential θ e s := by
  classical
  let P (z : TrackingState) := a ≤ θ*z.centered e ∧ z.compensator e ≤ v
  let c := Real.exp (-a + trackedPsi θ*v)
  let eStop := fun z => stop z ∨ P z
  change trackingExpect T F eStop (trackingBit P) n s ≤ c * trackingPotential θ e s
  have hp (z : TrackingState) : trackingBit P z ≤ c * trackingPotential θ e z := by
    by_cases h : P z
    · simp only [trackingBit, h, ite_true, c, trackingPotential, ← Real.exp_add, ← Real.exp_zero]
      apply Real.exp_le_exp.mpr
      have hh := mul_le_mul_of_nonneg_left h.2 (trackedPsi_nonneg θ)
      linarith [h.1]
    · exact (show trackingBit P z = 0 by simp [trackingBit,h]) ▸
        mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
  have h := trackingExpect_mono T F eStop _ _ hp n s
  rw [trackingExpect_scale] at h
  exact h.trans (mul_le_mul_of_nonneg_left (trackingPotential_stopped T F eStop e θ n s)
    (Real.exp_nonneg _))


theorem trackingHit_zero (T : Finset Offer) (F : Finset Edge) (stop P : TrackingState → Prop)
    (s : TrackingState) : trackingHit T F stop P 0 s = trackingBit P s := rfl

/-- Union over any finite index set on a single joint trajectory. Each
    summand is already a maximal-in-time hitting probability, so there is
    no factor equal to the number of accepted steps. -/
theorem trackingHit_union {I : Type*} (S : Finset I)
    (T : Finset Offer) (F : Finset Edge) (stop : TrackingState → Prop)
    (P : I → TrackingState → Prop) (n : ℕ) (s : TrackingState) :
    trackingHit T F stop (fun z => ∃ i ∈ S, P i z) n s ≤
      ∑ i ∈ S, trackingHit T F stop (P i) n s := by
  classical
  let U (z : TrackingState) := ∃ i ∈ S, P i z
  change trackingHit T F stop U n s ≤ _
  have hn (i : I) (k : ℕ) (z : TrackingState) : 0 ≤ trackingHit T F stop (P i) k z :=
    trackingHit_nonneg T F stop _ _ _
  have hnow (k : ℕ) (z : TrackingState) (h : U z) :
      trackingHit T F stop U k z ≤ ∑ i ∈ S, trackingHit T F stop (P i) k z := by
    obtain ⟨i,hi,hP⟩ := h
    rw [trackingHit_now T F stop U k z ⟨i,hi,hP⟩, ← trackingHit_now T F stop (P i) k z hP]
    exact Finset.single_le_sum (fun j _ => hn j k z) hi
  induction n generalizing s with
  | zero =>
    by_cases h : U s
    · exact hnow _ _ h
    · rw [trackingHit_zero, show trackingBit U s = 0 by simp [trackingBit,h]]
      exact Finset.sum_nonneg fun i _ => hn i _ _
  | succ n ih =>
    by_cases h : U s
    · exact hnow _ _ h
    by_cases hh : stop s ∨ ¬(ordinaryChoices T s.graph F).Nonempty
    · rw [trackingHit_stop T F stop U _ _ h hh]
      exact Finset.sum_nonneg fun i _ => hn i _ _
    push Not at hh
    have hsingle (i : I) (hi : i ∈ S) : ¬P i s := fun hx => h ⟨i,hi,hx⟩
    rw [trackingHit_go T F stop U _ _ h hh.1 hh.2]
    have hsum : (∑ i ∈ S, trackingHit T F stop (P i) (n+1) s) =
        ∑ i ∈ S, (∑ u ∈ ordinaryChoices T s.graph F,
          trackingHit T F stop (P i) n (trackingNext T F s u)) /
            (ordinaryChoices T s.graph F).card := by
      apply Finset.sum_congr rfl
      intro i hi
      exact trackingHit_go T F stop (P i) n s (hsingle i hi) hh.1 hh.2
    rw [hsum, ← Finset.sum_div, Finset.sum_comm]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun u _ => ih _) (Nat.cast_nonneg _)

/-- Uniform all-pair maximal bound through the stopped real chain.
    Choose positive θ for upward deviations and negative θ for downward
    deviations; `a` is the threshold after multiplying the deviation
    by θ. `E` can be the roster of all n² vertex pairs. -/
theorem trackingHit_allPairs_bennett (E : Finset Edge) (T : Finset Offer) (F : Finset Edge)
    (stop : TrackingState → Prop) (θ a v : ℝ) (n : ℕ) (s : TrackingState)
    (h0 : ∀ e ∈ E, s.centered e = 0 ∧ s.compensator e = 0) :
    trackingHit T F stop (fun z => ∃ e ∈ E, a ≤ θ*z.centered e ∧ z.compensator e ≤ v) n s ≤
      (E.card : ℝ) * Real.exp (-a + trackedPsi θ*v) := by
  apply (trackingHit_union E T F stop
    (fun e z => a ≤ θ*z.centered e ∧ z.compensator e ≤ v) n s).trans
  calc
    _ ≤ ∑ _ ∈ E, Real.exp (-a + trackedPsi θ*v) := Finset.sum_le_sum fun e he => by
      have hb := trackingHit_bennett T F stop e θ a v n s
      simpa [trackingPotential, (h0 e he).1, (h0 e he).2] using hb
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]


/-- Exact loss accounting: noise plus compensator is the actual codegree
    decrement. The count of lost wedges can never exceed its initial value. -/
def trackingInvariant (T : Finset Offer) (C : Edge → ℝ) (s : TrackingState) : Prop :=
  s.graph.Nodup ∧ ∀ e,
    s.centered e + s.compensator e = C e - ((allPairWedges T s.graph e).card : ℝ)

theorem trackingInvariant_next (T : Finset Offer) (F : Finset Edge)
    (C : Edge → ℝ) (s : TrackingState) (u : Offer) (hs : trackingInvariant T C s) :
    trackingInvariant T C (trackingNext T F s u) := by
  refine ⟨remove_nodup hs.1 u, ?_⟩
  intro e
  have hm : allPairWedges T (removeOffer s.graph u) e ⊆ allPairWedges T s.graph e := by
    intro t ht
    simp only [allPairWedges,Finset.mem_filter] at ht ⊢
    exact ⟨ht.1,ht.2.1,mem_of_mem_remove ht.2.2.1,mem_of_mem_remove ht.2.2.2⟩
  have hh := allPairKilled_card T s.graph hs.1 e u
  have hX : trackedLoss T s.graph e u =
      ((allPairWedges T s.graph e).card : ℝ) - ((allPairWedges T (removeOffer s.graph u) e).card : ℝ) := by
    unfold trackedLoss
    rw [hh, Nat.cast_sub (Finset.card_le_card hm)]
  dsimp only [trackingNext]
  rw [hX]
  linarith [hs.2 e]

/-- A structural invariant permits pointwise bounds only on truly
    reachable states, not hypothetical graphs with arbitrary counters. -/
theorem trackingExpect_mono_invariant (T : Finset Offer) (F : Finset Edge)
    (stop inv : TrackingState → Prop) (hinv : ∀ s u, inv s → inv (trackingNext T F s u))
    (f g : TrackingState → ℝ) (hfg : ∀ s, inv s → f s ≤ g s)
    (n : ℕ) (s : TrackingState) (hs : inv s) :
    trackingExpect T F stop f n s ≤ trackingExpect T F stop g n s := by
  classical
  induction n generalizing s with
  | zero => exact hfg s hs
  | succ n ih =>
    by_cases h : stop s ∨ ¬(ordinaryChoices T s.graph F).Nonempty
    · simpa only [trackingExpect_stop T F stop _ _ _ h] using hfg s hs
    · push Not at h
      rw [trackingExpect_go T F stop _ _ _ h.1 h.2, trackingExpect_go T F stop _ _ _ h.1 h.2]
      exact div_le_div_of_nonneg_right
        (Finset.sum_le_sum fun u _ => ih _ (hinv s u hs)) (Nat.cast_nonneg _)

/-- Self-bounding compensator, with no bound on the number of steps:
    an initial pair codegree at most N implies an exponentially unlikely
    crossing of 2N by its accumulated predictable loss. -/
theorem trackingHit_compensator_cap (T : Finset Offer) (F : Finset Edge)
    (stop : TrackingState → Prop) (C : Edge → ℝ) (e : Edge) (N : ℝ) (n : ℕ)
    (s : TrackingState) (hs : trackingInvariant T C s) (hC : C e ≤ N)
    (h0 : s.centered e = 0 ∧ s.compensator e = 0) :
    trackingHit T F stop (fun z => 2*N ≤ z.compensator e) n s ≤
      Real.exp (-((1-Real.log 2)*N/3)) := by
  classical
  let θ := -(Real.log 2)/3
  let a := (1-Real.log 2)*N/3
  let P (z : TrackingState) := 2*N ≤ z.compensator e
  let eStop (z : TrackingState) := stop z ∨ P z
  have hθ : θ ≤ 0 := by
    have h := Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num)
    dsimp [θ]; linarith
  have hψ : trackedPsi θ = -1/6 - θ := by
    have harg : 3*θ = -Real.log 2 := by dsimp [θ]; ring
    rw [trackedPsi, harg, Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ) < 2)]
    ring
  have hbound (z : TrackingState) (hz : trackingInvariant T C z) :
      trackingBit P z ≤ Real.exp (-a) * trackingPotential θ e z := by
    by_cases h : P z
    · simp only [trackingBit,h,ite_true,trackingPotential,← Real.exp_add,← Real.exp_zero]
      apply Real.exp_le_exp.mpr
      have hn : z.centered e + z.compensator e ≤ N := by
        rw [hz.2 e]
        have hz0 : 0 ≤ ((allPairWedges T z.graph e).card : ℝ) := Nat.cast_nonneg _
        linarith
      have hh := mul_le_mul_of_nonpos_left hn hθ
      rw [hψ]
      dsimp [P] at h
      dsimp [a,θ] at hh ⊢
      nlinarith [h]
    · exact (show trackingBit P z = 0 by simp [trackingBit,h]) ▸
        mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
  have hb := trackingExpect_mono_invariant T F eStop (trackingInvariant T C)
    (trackingInvariant_next T F C) _ _ hbound n s hs
  rw [trackingExpect_scale] at hb
  have hsuper := trackingPotential_stopped T F eStop e θ n s
  rw [show trackingPotential θ e s = 1 by simp [trackingPotential,h0.1,h0.2]] at hsuper
  have hf := hb.trans (mul_le_mul_of_nonneg_left hsuper (Real.exp_nonneg (-a)))
  simpa only [trackingHit, eStop, P, mul_one, a] using hf


theorem trackingHit_mono (T : Finset Offer) (F : Finset Edge) (stop P Q : TrackingState → Prop)
    (hPQ : ∀ z, P z → Q z) (n : ℕ) (s : TrackingState) :
    trackingHit T F stop P n s ≤ trackingHit T F stop Q n s := by
  classical
  induction n generalizing s with
  | zero =>
    by_cases h : P s
    · rw [trackingHit_now T F stop P 0 s h, trackingHit_now T F stop Q 0 s (hPQ s h)]
    · rw [trackingHit_zero, show trackingBit P s = 0 by simp [trackingBit,h]]
      exact trackingHit_nonneg T F stop Q _ _
  | succ n ih =>
    by_cases h : P s
    · rw [trackingHit_now T F stop P _ _ h, trackingHit_now T F stop Q _ _ (hPQ s h)]
    by_cases hq : Q s
    · rw [trackingHit_now T F stop Q _ _ hq]
      -- A first-hit probability is at most one, as seen by direct kernel recursion.
      have hle : ∀ k z, trackingHit T F stop P k z ≤ 1 := by
        intro k
        induction k with
        | zero =>
          intro z
          by_cases h : P z <;> simp [trackingHit_zero,trackingBit,h]
        | succ k hk =>
          intro z
          by_cases h : P z
          · rw [trackingHit_now T F stop P _ _ h]
          by_cases hz : stop z ∨ ¬(ordinaryChoices T z.graph F).Nonempty
          · rw [trackingHit_stop T F stop P _ _ h hz]
            norm_num
          push Not at hz
          rw [trackingHit_go T F stop P _ _ h hz.1 hz.2]
          have hc : 0 < ((ordinaryChoices T z.graph F).card : ℝ) := by
            exact_mod_cast Finset.card_pos.mpr hz.2
          apply (div_le_iff₀ hc).mpr
          simp only [one_mul]
          calc
            _ ≤ ∑ _ ∈ ordinaryChoices T z.graph F, (1:ℝ) := Finset.sum_le_sum fun u _ => hk _
            _ = _ := by simp
      simpa using hle (n+1) s
    by_cases hs : stop s ∨ ¬(ordinaryChoices T s.graph F).Nonempty
    · rw [trackingHit_stop T F stop P _ _ h hs, trackingHit_stop T F stop Q _ _ hq hs]
    push Not at hs
    rw [trackingHit_go T F stop P _ _ h hs.1 hs.2, trackingHit_go T F stop Q _ _ hq hs.1 hs.2]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun u _ => ih _)
      (Nat.cast_nonneg _)

theorem trackingHit_or (T : Finset Offer) (F : Finset Edge) (stop P Q : TrackingState → Prop)
    (n : ℕ) (s : TrackingState) :
    trackingHit T F stop (fun z => P z ∨ Q z) n s ≤
      trackingHit T F stop P n s + trackingHit T F stop Q n s := by
  classical
  let R (b : Bool) := if b then P else Q
  have h := trackingHit_union (Finset.univ : Finset Bool) T F stop R n s
  have he : (fun z => ∃ i ∈ (Finset.univ : Finset Bool), R i z) = (fun z => P z ∨ Q z) := by
    funext z
    apply propext
    simp [R, Bool.exists_bool, or_comm]
  rw [he] at h
  simpa [R, Fintype.sum_bool, add_comm] using h

theorem trackedPsi_le_square (θ : ℝ) (hθ : |θ| ≤ 1/3) : trackedPsi θ ≤ 3*θ^2 := by
  have h : |3*θ| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3)]
    linarith
  have hh := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le h)).2
  unfold trackedPsi
  nlinarith

/-- All times up to any finite horizon: centered tracking loss around
    the genuine compensator, with no pre-imposed variance bound. An
    available pair codegree upper bound N yields a sub-Gaussian scale
    `sqrt(N)`; the explicit failure is per pair, not per step. -/
theorem trackingHit_allPairs_innovation (E : Finset Edge) (T : Finset Offer) (F : Finset Edge)
    (stop : TrackingState → Prop) (C : Edge → ℝ) (N x : ℝ) (hn : 0 < N) (hx : 0 ≤ x)
    (hbig : x ≤ 4*N) (n : ℕ) (s : TrackingState) (hs : trackingInvariant T C s)
    (hC : ∀ e ∈ E, C e ≤ N)
    (h0 : ∀ e ∈ E, s.centered e = 0 ∧ s.compensator e = 0) :
    trackingHit T F stop (fun z => ∃ e ∈ E, x ≤ |z.centered e|) n s ≤
      (E.card : ℝ) * (2*Real.exp (-(x^2/(24*N))) + Real.exp (-((1-Real.log 2)*N/3))) := by
  classical
  let θ := x/(12*N)
  let h := Real.exp (-(x^2/(24*N)))
  let cap := Real.exp (-((1-Real.log 2)*N/3))
  have hθ : 0 ≤ θ := div_nonneg hx (by positivity)
  have hθ1 : θ ≤ 1/3 := by
    apply (div_le_iff₀ (by positivity : 0 < 12*N)).mpr
    linarith
  have heq : -(θ*x)+3*θ^2*(2*N) = -(x^2/(24*N)) := by
    dsimp [θ]
    field_simp; ring
  have hb (e : Edge) (he : e ∈ E) (c : ℝ) (hc : c=θ ∨ c= -θ) :
      trackingHit T F stop (fun z => θ*x ≤ c*z.centered e ∧ z.compensator e ≤ 2*N) n s ≤ h := by
    have hψ : trackedPsi c ≤ 3*θ^2 := by
      rcases hc with rfl | rfl
      · exact trackedPsi_le_square θ (by rwa [abs_of_nonneg hθ])
      · simpa only [neg_sq] using trackedPsi_le_square (-θ) (by rwa [abs_neg, abs_of_nonneg hθ])
    have hstep := trackingHit_bennett T F stop e c (θ*x) (2*N) n s
    rw [show trackingPotential c e s = 1 by simp [trackingPotential,(h0 e he).1,(h0 e he).2],mul_one] at hstep
    have hh : -(θ*x)+trackedPsi c*(2*N) ≤ -(x^2/(24*N)) := by
      rw [← heq]
      linarith [mul_le_mul_of_nonneg_right hψ (show 0 ≤ 2*N by positivity)]
    exact hstep.trans (Real.exp_le_exp.mpr hh)
  have hp (e : Edge) (he : e ∈ E) :
      trackingHit T F stop (fun z => x ≤ |z.centered e|) n s ≤ 2*h+cap := by
    let P (z : TrackingState) := θ*x ≤ θ*z.centered e ∧ z.compensator e ≤ 2*N
    let Q (z : TrackingState) := θ*x ≤ (-θ)*z.centered e ∧ z.compensator e ≤ 2*N
    let R (z : TrackingState) := 2*N ≤ z.compensator e
    have hcover (z : TrackingState) (hz : x ≤ |z.centered e|) : (P z ∨ Q z) ∨ R z := by
      by_cases hr : R z
      · exact Or.inr hr
      have hv : z.compensator e ≤ 2*N := le_of_not_ge hr
      by_cases hh : 0 ≤ z.centered e
      · rw [abs_of_nonneg hh] at hz
        exact Or.inl (Or.inl ⟨mul_le_mul_of_nonneg_left hz hθ,hv⟩)
      · rw [abs_of_neg (lt_of_not_ge hh)] at hz
        exact Or.inl (Or.inr ⟨by nlinarith [mul_le_mul_of_nonneg_left hz hθ],hv⟩)
    apply (trackingHit_mono T F stop _ _ hcover n s).trans
    have h1 := trackingHit_or T F stop (fun z => P z ∨ Q z) R n s
    have h2 := trackingHit_or T F stop P Q n s
    have h3 := hb e he θ (Or.inl rfl)
    have h4 := hb e he (-θ) (Or.inr rfl)
    have h5 := trackingHit_compensator_cap T F stop C e N n s hs (hC e he) (h0 e he)
    change trackingHit T F stop P n s ≤ h at h3
    change trackingHit T F stop Q n s ≤ h at h4
    change trackingHit T F stop R n s ≤ cap at h5
    linarith
  apply (trackingHit_union E T F stop (fun e z => x ≤ |z.centered e|) n s).trans
  calc
    _ ≤ ∑ _ ∈ E, (2*h+cap) := Finset.sum_le_sum hp
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]

end JSP960.RemovalTerminalLaw
