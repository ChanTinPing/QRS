module

public import BookSingleSurvivalIntegerCut
public import BookPrivateCavityManuscriptThinBook
@[expose] public section

namespace JSP960.BookPrivateCavity
open JSP960.BookSingleSurvival.IntegerCut
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookJointSurvival
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Replay JSP960.BookSingleSurvival.Eager
open Filter Real MeasureTheory Set
open scoped BigOperators ENNReal Topology
noncomputable local instance : DecidableEq Offer := Classical.decEq _

theorem wheel_completeMass_choose (N : ℕ) :
    completeMass (N:ℝ)=(N.choose 2:ℝ) := by rw [Nat.cast_choose_two]; rfl

theorem wheel_integerCut_density (N : ℕ) (ε : ℝ) :
    wheelCutDensity N (N.choose 2:ℝ) (actualCut ε N)=actualCodegreeTarget ε N := rfl

/-- Exact mass and density bounds at the shared integer cut and every
earlier accepted index. No change of rounding or time is used. -/
theorem wheel_integerCut_corridor {N : ℕ} (hN : 12≤N) {ε : ℝ} (hε : 0≤ε) (hε1 : ε≤1/2) :
    let m₀ := (N.choose 2:ℝ);
    let H := actualCut ε N;
    ∀ i≤H, (N:ℝ)^(3/2+ε)/4≤wheelCutMass m₀ i ∧
      wheelCutMass m₀ i≤m₀ ∧ (N:ℝ)^(2*ε)≤wheelCutDensity N m₀ i ∧
      wheelCutDensity N m₀ i≤(N:ℝ) := by
  let m₀ := (N.choose 2:ℝ)
  let H := actualCut ε N
  have h12 : (12:ℝ)≤N := by exact_mod_cast hN
  have hN1 : (1:ℝ)≤N := by linarith
  have hN0 : (0:ℝ)<N := by linarith
  have hm0 : 0<m₀ := by
    change (0:ℝ)<(N.choose 2:ℝ)
    exact_mod_cast (Nat.choose_pos (show 2≤N by omega))
  have hm₀ : (N:ℝ)^2/4≤m₀ := by
    unfold m₀
    rw [Nat.cast_choose_two]
    nlinarith [mul_nonneg hN0.le (show 0≤(N:ℝ)-2 by linarith)]
  have ⟨hρ,_,hD,_⟩ := integer_cut_polynomial_corridor hε hε1 hN
  have hρ0 : 0<polynomialTarget ε N := Real.rpow_pos_of_pos hN0 _
  have hmH : 0<wheelCutMass m₀ H := by
    change 0<m₀-3*(H:ℝ)
    have h := hρ0.trans_le hρ
    change 0<(m₀-3*(H:ℝ))/m₀ at h
    exact (div_pos_iff_of_pos_right hm0).mp h
  dsimp only
  intro i hi
  have hi' : (i:ℝ)≤H := by exact_mod_cast hi
  have hMM : wheelCutMass m₀ H≤wheelCutMass m₀ i := by unfold wheelCutMass; linarith only [hi']
  have hMU : wheelCutMass m₀ i≤m₀ := by unfold wheelCutMass; linarith [Nat.cast_nonneg (α:=ℝ) i]
  have hp : wheelCutMass m₀ H/m₀≤wheelCutMass m₀ i/m₀ :=
    div_le_div_of_nonneg_right hMM hm0.le
  have hp0 : 0≤wheelCutMass m₀ H/m₀ := div_nonneg hmH.le hm0.le
  refine ⟨?_,hMU,?_,?_⟩
  · have hp' : polynomialTarget ε N≤wheelCutMass m₀ i/m₀ := hρ.trans hp
    have h1 := mul_le_mul_of_nonneg_left hm₀ hρ0.le
    have h2 := (le_div_iff₀ hm0).mp hp'
    refine le_trans ?_ (h1.trans h2)
    apply le_of_eq
    unfold polynomialTarget
    rw [← mul_div_assoc,← Real.rpow_natCast,← Real.rpow_add hN0]
    push_cast
    congr 2
    ring
  · change (N:ℝ)^(2*ε)≤(N:ℝ)*(wheelCutMass m₀ i/m₀)^2
    exact hD.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp0 hp 2) hN0.le)
  · change (N:ℝ)*(wheelCutMass m₀ i/m₀)^2≤(N:ℝ)
    have hP := (div_le_one₀ hm0).mpr hMU
    simpa using mul_le_mul_of_nonneg_left (pow_le_one₀ (hp0.trans hp) hP (n:=2)) hN0.le

theorem wheel_integerCut_log_span {N : ℕ} (hN : 12≤N) {ε : ℝ} (hε : 0≤ε) (hε1 : ε≤1/2) :
    Real.log (N.choose 2:ℝ)-Real.log (wheelCutMass (N.choose 2:ℝ) (actualCut ε N))≤2*Real.log N := by
  have h12 : (12:ℝ)≤N := by exact_mod_cast hN
  have hN1 : (1:ℝ)≤N := by linarith
  have hm0 : (0:ℝ)<(N.choose 2:ℝ) := by exact_mod_cast Nat.choose_pos (show 2≤N by omega)
  have hm0' : (N.choose 2:ℝ)≤(N:ℝ)^2 := by rw [Nat.cast_choose_two]; nlinarith [sq_nonneg (N:ℝ)]
  have H := (wheel_integerCut_corridor hN hε hε1 _ le_rfl).1
  have hNM : (N:ℝ)≤(N:ℝ)^(3/2+ε) := by
    exact (Real.rpow_one (N:ℝ)).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith))
  have hML : 1≤wheelCutMass (N.choose 2:ℝ) (actualCut ε N) := by
    linarith only [h12,H,hNM]
  have hl := Real.log_le_log hm0 hm0'
  rw [Real.log_pow] at hl
  norm_num at hl
  have hEmit := Real.log_nonneg hML
  linarith only [hl,hEmit]

theorem eventually_integerCut_private_book
    {a ε : ℝ} (ha : 0<a) (ha1 : a≤1) (hε : 0<ε) (hε1 : ε≤1/2)
    (haε : a/4≤2*ε) (j k : ℕ) (hj : 3≤2^(j+1))
    (hSize : 1≤(2*ε)*((2^j-1:ℕ):ℝ))
    (hk : 8≤((a/4)/(2*((2^(j+1):ℕ):ℝ)))*(k:ℝ)) :
    ∀ᶠ N : ℕ in atTop,
      ∀ (g : Graph) (os : List Offer) (_hw : ∀ t ∈ os.toFinset, Eligible g t),
      let x := (N:ℝ)
      let H := actualCut ε N
      let m₀ := (N.choose 2:ℝ)
      let D := wheelCutDensity N m₀ H
      (∀ t, Eligible g t → t ∈ os.toFinset) →
      (∀ e ∈ g.toFinset,e.1 < e.2) → (∀ e ∈ g.toFinset,e.2 < N) →
      (∀ e ∈ g.toFinset, |((edgeHitChoices os.toFinset e).card:ℝ)-D| ≤ x^(-a)*D) →
      wheelGuard N H (2^(j+1)-3) m₀ (x^(-a/4)) H g →
      ∀ (_w : CutEdge g) (Root : Type*) [Fintype Root] [DecidableEq Root] (L n : ℕ),
      n-1 ≤ L → 8*Real.exp 1*D ≤ n →
      ∀ (tags : List Root) (e : Root → CutEdge g),
      let E := 3*x^(-a/16)
      let J := tags.toFinset
      let mass := ((Measure.pi (fun _ : Address Root g os L => clockMeasure))
        {get | ((book (fun o => catalog (nextCall o)) n
          (rootInput tags (fun tag => {e tag}) (1:ℝ))).run get).2 = true}).toReal
      (1-E)^J.card ≤ mass / benchmark D 1 ^ J.card ∧
      mass / benchmark D 1 ^ J.card ≤ (1+E)^J.card := by
  have ha' : 0 < a/4 := by linarith
  have ha1' : a/4 ≤ (1:ℝ) := by linarith
  have hbase := eventually_wheels_to_canonical_private_book j k ha' ha1' haε hj hSize hk
  filter_upwards [hbase,eventually_ge_atTop (12:ℕ)] with N hbaseN hN
  intro g os hw
  dsimp only
  intro hpool hsort hbound hguard hWheel w Root iF iD L n hn hDepth tags e
  let x := (N:ℝ)
  let H := actualCut ε N
  let m₀ := (N.choose 2:ℝ)
  let D := wheelCutDensity N m₀ H
  let δ := x^(-a)
  let η := x^(-a/4)
  have hx : 2 ≤ x := by change (2:ℝ) ≤ (N:ℝ); exact_mod_cast (show 2≤N by omega)
  have hX1 : 1 ≤ x := by linarith
  have hB := wheel_integerCut_corridor hN hε.le hε1 H le_rfl
  have hDlo : x^(2*ε)≤D := hB.2.2.1
  have hδ0 : 0 ≤ δ := Real.rpow_nonneg (by linarith) _
  have hδ : δ ≤ x^(-(a/4)) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hη : η ≤ x^(-(a/4)) := by unfold η; rw [neg_div]
  have hWheel' := hWheel.resolve_left (lt_irrefl H)
  have hl (u : GraphVertex g) (b : ℕ) (hb : b+3 < 2^(j+1)) :
      ((motifLive (Finset.univ : Finset (WheelEmbedding N b u.1))
        wheelRequired g).card:ℝ) ≤ 2*D^(b+3) := by
    have hb' : b ≤ (2^(j+1)-3) := by omega
    have h := hWheel' ⟨u.1,graphVertex_lt_of_bounded hsort hbound u⟩ b hb'
    have hη1 : η ≤ 1 := by
      unfold η
      rw [← Real.rpow_zero x]
      exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    exact h.le.trans (mul_le_mul_of_nonneg_right (by linarith) (by
      exact pow_nonneg ((Real.rpow_pos_of_pos (by linarith) _).le.trans hDlo) _))
  have hm (u : GraphVertex g) :
      ((motifLive (Finset.univ : Finset (WheelEmbedding N (2^(j+1)-3) u.1))
        wheelRequired g).card:ℝ) ≤ (1+η)*D^(2^(j+1)) := by
    have h := (hWheel' ⟨u.1,graphVertex_lt_of_bounded hsort hbound u⟩ (2^(j+1)-3) le_rfl).le
    rw [show 2^(j+1)-3+3=2^(j+1) by omega] at h
    exact h
  have hh := hbaseN g os hw D δ η hDlo hB.2.2.2 hδ0 hδ hη hpool hsort hbound hguard hl hm
    w Root L n hn hDepth tags e
  dsimp only at hh
  simpa only [show (-(a/4))/4 = -a/16 by ring] using hh


end JSP960.BookPrivateCavity

