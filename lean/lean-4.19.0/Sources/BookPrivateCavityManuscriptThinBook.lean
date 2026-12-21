module

public import BookPrivateCavityThinWheelInstantiation
public import BookPrivateCavityPhysicalBookAsymptotic
@[expose] public section

namespace JSP960.BookPrivateCavity
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookJointSurvival
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Replay JSP960.BookSingleSurvival.Eager
open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology
noncomputable local instance : DecidableEq Offer := Classical.decEq _

theorem graphVertex_lt_of_bounded {N : ℕ} {g : Graph}
    (hsort : ∀ e ∈ g.toFinset, e.1 < e.2)
    (hbound : ∀ e ∈ g.toFinset, e.2 < N) (u : GraphVertex g) : u.1 < N := by
  have h := u.2
  change u.1 ∈ (g.toFinset.image Prod.fst) ∪ (g.toFinset.image Prod.snd) at h
  rcases Finset.mem_union.mp h with h | h
  · obtain ⟨e,he,hu⟩ := Finset.mem_image.mp h
    exact hu ▸ (hsort e he).trans (hbound e he)
  · obtain ⟨e,he,hu⟩ := Finset.mem_image.mp h
    exact hu ▸ hbound e he

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- Deterministic endpoint of the thin-prefix route for the manuscript
cut ε=1/2000. All wheel lengths up to 8192 suffice, and the output uses
actual canonical finite private books at linear depth. -/


theorem eventually_manuscript_thin_private_book
    {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1/1000) (k : ℕ)
    (hk : 8 ≤ ((a/4)/16384)*(k:ℝ)) :
    ∀ᶠ N : ℕ in atTop,
      ∀ (g : Graph) (os : List Offer) (_hw : ∀ t ∈ os.toFinset, Eligible g t),
      let x := (N:ℝ)
      let H := thinAcceptedSteps (1/2000) x
      let m₀ := completeMass x
      let D := wheelCutDensity N m₀ H
      (∀ t, Eligible g t → t ∈ os.toFinset) →
      (∀ e ∈ g.toFinset,e.1 < e.2) → (∀ e ∈ g.toFinset,e.2 < N) →
      (∀ e ∈ g.toFinset, |((edgeHitChoices os.toFinset e).card:ℝ)-D| ≤ x^(-a)*D) →
      wheelGuard N H 8189 m₀ (x^(-a/4)) H g →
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
  have hAs : a/4 ≤ (1/1000:ℝ) := by linarith
  have hNcast : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hcut := hNcast.eventually (eventually_thin_target_under_complete
    (show (1/2000:ℝ)<1/2 by norm_num))
  have hbase := eventually_wheels_to_canonical_private_book 12 k ha' ha1' hAs
    (show 3 ≤ (2:ℕ)^(12+1) by norm_num)
    (show 1 ≤ (1/1000:ℝ)*((2^12-1:ℕ):ℝ) by norm_num)
    (by
      rw [show (2:ℕ)^(12+1) = 8192 by rfl,Nat.cast_ofNat,
        show (2:ℝ)*8192 = 16384 by norm_num]
      exact hk)
  filter_upwards [hbase,hcut,eventually_ge_atTop (2:ℕ)] with N hbaseN hcutN hN
  intro g os hw
  dsimp only
  intro hpool hsort hbound hguard hWheel w Root iF iD L n hn hDepth tags e
  let x := (N:ℝ)
  let H := thinAcceptedSteps (1/2000) x
  let m₀ := completeMass x
  let D := wheelCutDensity N m₀ H
  let δ := x^(-a)
  let η := x^(-a/4)
  have hx : 2 ≤ x := by change (2:ℝ) ≤ (N:ℝ); exact_mod_cast hN
  have hX1 : 1 ≤ x := by linarith
  have hB := thin_cut_codegree_bounds hcutN hx (i:=H) le_rfl
  have hDlo : x^(1/1000:ℝ) ≤ D := by
    rw [show (1/1000:ℝ)=2*(1/2000:ℝ) by norm_num]
    exact hB.2.2.1
  have hδ0 : 0 ≤ δ := Real.rpow_nonneg (by linarith) _
  have hδ : δ ≤ x^(-(a/4)) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hη : η ≤ x^(-(a/4)) := by unfold η; rw [neg_div]
  have hWheel' := hWheel.resolve_left (lt_irrefl H)
  have hl (u : GraphVertex g) (b : ℕ) (hb : b+3 < 2^(12+1)) :
      ((motifLive (Finset.univ : Finset (WheelEmbedding N b u.1))
        wheelRequired g).card:ℝ) ≤ 2*D^(b+3) := by
    have hb' : b ≤ 8189 := by omega
    have h := hWheel' ⟨u.1,graphVertex_lt_of_bounded hsort hbound u⟩ b hb'
    have hη1 : η ≤ 1 := by
      unfold η
      rw [← Real.rpow_zero x]
      exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    exact h.le.trans (mul_le_mul_of_nonneg_right (by linarith) (by
      exact pow_nonneg ((Real.rpow_pos_of_pos (by linarith) _).le.trans hDlo) _))
  have hAt (u : GraphVertex g) (b K : ℕ) (hb : b ≤ 8189) (hK : b+3 = K) :
      ((motifLive (Finset.univ : Finset (WheelEmbedding N b u.1))
        wheelRequired g).card:ℝ) ≤ (1+η)*D^K := by
    rw [← hK]
    exact (hWheel' ⟨u.1,graphVertex_lt_of_bounded hsort hbound u⟩ b hb).le
  have hm (u : GraphVertex g) :
      ((motifLive (Finset.univ : Finset (WheelEmbedding N (2^(12+1)-3) u.1))
        wheelRequired g).card:ℝ) ≤ (1+η)*D^(2^(12+1)) := by
    exact hAt u (2^(12+1)-3) (2^(12+1)) (by norm_num) (by norm_num)



  have hh := hbaseN g os hw D δ η hDlo hB.2.2.2 hδ0 hδ hη hpool hsort hbound hguard hl hm
    w Root L n hn hDepth tags e
  dsimp only at hh
  simpa only [show (-(a/4))/4 = -a/16 by ring] using hh

end JSP960.BookPrivateCavity

