module

public import RemovalTerminalLawEarlyTrackingBFLOuterTail
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess
open scoped BigOperators

theorem binomial_decay_second (k : ℕ) (x : ℝ) (hx : 0≤x) (hx' : x≤1) :
    let δ := (k:ℝ)*x-(1-(1-x)^k)
    0≤δ ∧ δ≤(k.choose 2:ℝ)*x^2 := by
  dsimp only
  induction k with
  | zero => simp
  | succ k ih =>
    let B := 1-(1-x)^k
    have hB : 0≤B :=
      sub_nonneg.mpr (pow_le_one₀ (by linarith) (by linarith))
    have hB' : B≤k*x := by dsimp [B]; linarith only [ih.1]
    have hrec : ((k+1:ℕ):ℝ)*x-(1-(1-x)^(k+1)) =
        ((k:ℝ)*x-B)+x*B := by dsimp [B]; rw [pow_succ,Nat.cast_succ]; ring
    have hch : ((k+1).choose 2:ℝ)=(k.choose 2:ℝ)+k := by
      rw [show (2:ℕ)=1+1 by decide,Nat.choose_succ_succ,Nat.choose_one_right,Nat.cast_add]
      exact add_comm _ _
    rw [hrec,hch]
    refine ⟨add_nonneg ih.1 (mul_nonneg hx hB),?_⟩
    calc
      _ ≤ (k.choose 2:ℝ)*x^2+x*(k*x) :=
        add_le_add ih.2 (mul_le_mul_of_nonneg_left hB' hx)
      _ = _ := by ring

theorem rootedExtLossMean_corridor (I : Type*) (R : Finset I) (S : I→Finset Edge)
    (T : Finset Offer) (g : Graph) (hnd : g.Nodup)
    (k : ℕ) (hcard : ∀ f∈liveRootedExtensions R S g,(S f).card=k)
    (c r : ℝ) (hrow : ∀ e∈g.toFinset,
      c-r≤((trackingWedges T g e).card:ℝ) ∧ ((trackingWedges T g e).card:ℝ)≤c+r) :
    let Q := ((ordinaryChoices T g ∅).card:ℝ)
    let W := rootedExtCount R S g
    W*(k*(c-r)-(k.choose 2:ℝ))/Q≤rootedExtLossMean R S T ∅ g ∧
      rootedExtLossMean R S T ∅ g≤W*k*(c+r)/Q := by
  classical
  have hchoices : ordinaryChoices T g ∅ = liveProposals T g := by
    ext u
    simp [ordinaryChoices,liveProposals,touches]
  have H := rootedExtension_corridor_loss R S T g hnd k hcard c r hrow
  dsimp only at H ⊢
  unfold rootedExtLossMean rootedExtLoss rootedExtCount
  rw [hchoices]
  exact ⟨div_le_div_of_nonneg_right H.1 (Nat.cast_nonneg _),
    div_le_div_of_nonneg_right H.2 (Nat.cast_nonneg _)⟩

set_option maxHeartbeats 800000 in
theorem rootedExtNormalized_bias_of_codegree {I : Type*} (R : Finset I) (S : I→Finset Edge)
    (T : Finset Offer) (g : Graph) (hnd : g.Nodup) (hA : (ordinaryChoices T g ∅).Nonempty)
    (m s r : ℝ) (hm : 3<m) (hs : 0<s) (_hr : 0≤r)
    (k : ℕ) (hcard : ∀ f∈liveRootedExtensions R S g,(S f).card=k)
    (hrow : ∀ e∈g.toFinset,
      3*((ordinaryChoices T g ∅).card:ℝ)/m-r≤((trackingWedges T g e).card:ℝ) ∧
      ((trackingWedges T g e).card:ℝ)≤3*((ordinaryChoices T g ∅).card:ℝ)/m+r) :
    let Q := ((ordinaryChoices T g ∅).card:ℝ)
    let W := rootedExtCount R S g
    let d := rootedExtLossMean R S T ∅ g
    let s' := s*(1-3/m)^k
    |(W-d)/s'-W/s|≤(W*(k*r+(k.choose 2:ℝ))/Q+W*(k.choose 2:ℝ)*(3/m)^2)/s' ∧
      d≤3*k*W/m+W*k*r/Q := by
  let Q := ((ordinaryChoices T g ∅).card:ℝ)
  let W := rootedExtCount R S g
  let d := rootedExtLossMean R S T ∅ g
  let a := (k.choose 2:ℝ)
  let x := 3/m
  let b := 1-(1-x)^k
  let s' := s*(1-x)^k
  have hQ : 0<Q := by
    change 0<((ordinaryChoices T g ∅).card:ℝ)
    exact_mod_cast Finset.card_pos.mpr hA
  have hm' : 0<m := by linarith
  have hx : 0≤x := by dsimp [x]; positivity
  have hx' : x<1 := by dsimp [x]; exact (div_lt_iff₀ hm').mpr (by simpa using hm)
  have hW : 0≤W := by dsimp [W,rootedExtCount]; positivity
  have hS' : 0<s' := mul_pos hs (pow_pos (sub_pos.mpr hx') _)
  have H := rootedExtLossMean_corridor I R S T g hnd k hcard (3*Q/m) r hrow
  dsimp only at H
  change W*(k*(3*Q/m-r)-a)/Q≤d ∧ d≤W*k*(3*Q/m+r)/Q at H
  have h₁ : W*(k*(3*Q/m-r)-a)/Q = W*k*x-W*(k*r+a)/Q := by
    dsimp [x]; field_simp [hm'.ne',hQ.ne']; ring
  have h₂ : W*k*(3*Q/m+r)/Q = W*k*x+W*k*r/Q := by
    dsimp [x]; field_simp [hm'.ne',hQ.ne']
  rw [h₁,h₂] at H
  have hbin := binomial_decay_second k x hx hx'.le
  change 0≤k*x-b ∧ k*x-b≤a*x^2 at hbin
  have hb₁ := mul_le_mul_of_nonneg_left hbin.1 hW
  have hb₂ := mul_le_mul_of_nonneg_left hbin.2 hW
  have hb₁' : 0≤W*k*x-W*b := by
    calc
      _ = W*0 := by ring
      _ ≤ _ := hb₁
      _ = _ := by ring
  have hb₂' : W*k*x-W*b≤W*a*x^2 := by
    calc
      _ = W*(k*x-b) := by ring
      _ ≤ _ := hb₂
      _ = _ := by ring
  have hc : 0≤W*a/Q := by dsimp [a]; positivity
  have hEq : (W-d)/s'-W/s=(W*b-d)/s' := by
    dsimp [b,s']
    field_simp [hs.ne', (pow_pos (sub_pos.mpr hx') k).ne']
    ring
  change |(W-d)/s'-W/s|≤(W*(k*r+a)/Q+W*a*x^2)/s' ∧ d≤3*k*W/m+W*k*r/Q
  refine ⟨?_,H.2.trans_eq ?_⟩
  · rw [hEq,abs_div,abs_of_pos hS']
    apply div_le_div_of_nonneg_right _ hS'.le
    apply abs_le.mpr
    constructor
    · have hc' : W*(k*r+a)/Q = W*k*r/Q+W*a/Q := by ring
      rw [hc']
      calc
        _ ≤ -(W*k*r/Q+W*a*x^2) := neg_le_neg (add_le_add_left (le_add_of_nonneg_right hc) _)
        _ = (W*k*x-(W*k*x+W*k*r/Q))-W*a*x^2 := by ring
        _ ≤ (W*k*x-d)-(W*k*x-W*b) :=
          sub_le_sub (sub_le_sub_left H.2 _) hb₂'
        _ = _ := by ring
    · have ha : 0≤W*a*x^2 := by dsimp [a]; positivity
      calc
        _ ≤ W*k*x-d := sub_le_sub_right (sub_nonneg.mp hb₁') _
        _ ≤ W*k*x-(W*k*x-W*(k*r+a)/Q) := sub_le_sub_left H.1 _
        _ = W*(k*r+a)/Q := by ring
        _ ≤ _ := le_add_of_nonneg_right ha
  · dsimp [x]; ring

end JSP960.RemovalTerminalLaw
