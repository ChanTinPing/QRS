module

public import ERReportNominalBranch
public import ERReportD2Envelope
@[expose] public section

/-! Uniform whole-observation D2 at each real late Buffer and
physically decoded branch. The four errors in the deterministic
envelope are not supplied as hypotheses by the caller. -/
open scoped Classical Topology BigOperators
open Filter Finset Real Response.ER Response.ER.Probe Response.ER.Pins
open Response.SATGraph hiding Slots
open Response.SATGraph.Pairing Response.Observation
open Response.ER.Profile Response.ERLower.Macro
noncomputable section
namespace Response.ERLower.ReportFixed

variable {A : Type} [Fintype A] {d : ℝ} (hd : 0 < d) {l k : ℕ}
  (stars : Stars l A k) (rev : A → A)

set_option maxHeartbeats 2000000 in
theorem actual_late_nomination_emission (K : ℕ) {p₀ : ℝ} (hp : 0 < p₀)
    (hp₀ : ∀ a, p₀ ≤ (marginal hd stars).w a) :
    ∀ᶠ i in atTop, ∀ j : ℕ, j ≤ N d l i → earlyPairs l i ≤ j*B l →
    ∀ (z : Z l), z.val ≤ K →
    ∀ (b : Buffer hd stars rev j ((j*B l-(hiddenPairs l i+B l)-z.val)+z.val)
      (hiddenPairs l i+B l) (radius i)) (r : Slots (j*B l)),
    ∃ hRare : exposure A l j ((j*B l-(hiddenPairs l i+B l)-z.val)+z.val) (radius i) <
      prob b.trial.q (keep (physicalNominationGuard z b r)),
    ∀ {O : Type} [Fintype O] (E F : (x : Input l A k j) → Pairing rev (b.trial.words x) → Probe.Law O)
      (fallback : Input l A k j → Counts (RequestOrbit rev) → Probe.Law O),
    (∀ x P, posteriorL1 (E x P) (F x P) ≤
      2*(reportPinDepth i:ℝ)*((z.val+1:ℕ):ℝ)/((2*(j*B l):ℕ):ℝ)) →
    let R := trueNominalStar r z
    let Ty := physicalNominationGuard z b r
    let B₁ := typedBufferStage b Ty (physical_nomination_guard_pos z b r) hRare
    let q := prefixLaw B₁.q B₁.requests (j*B l-(hiddenPairs l i+B l)-z.val)
    let guard := oldBandEvent (rev:=rev) R B₁.words B₁.requests (radius i+(z.val+1:ℕ))
    posteriorL1
      (actualTypedBranchEmit (T := ERPublicSlotType l) (O := O)
        b.trial actualTagOnPublic
        (fun (x : b.trial.Hidden) _ => E (b.trial.raw x) (b.trial.state x))
        (r,⟨z,nominalPortAddress r z⟩))
      (SATGraph.mix (after q (keep guard))
        (trueShortReattachKernel B₁ R r (true_nominal_root_mem r z) F fallback)) ≤
        actualD2Envelope (A:=A) hd l K p₀ i := by
  have hz : Tendsto (lossTail A) atTop (𝓝 0) := by
    simpa only [pow_zero,one_mul] using loss_rapid A 0
  filter_upwards [actual_late_typed_geometry l K hp, late_short_request_uniform l K,
    actual_nominal_old_band_uniform hd stars rev, exposure_uniform hd A l,
    hz.eventually (gt_mem_nhds (actual_public_degree_floor_pos hd l))]
    with i geom rates bg expo small
  intro j jtop jlo z zK b r
  let H := hiddenPairs l i+B l
  let n := j*B l-H-z.val
  let Ty := physicalNominationGuard z b r
  let R := trueNominalStar r z
  let L := (↑(j*B l):ℝ)*p₀
  have rates₀ : (earlyPairs l i:ℝ)/2 ≤ (n:ℝ) := rates j z.val jlo zK
  obtain ⟨hH,hn,hlen,hL,hs,hdemand,hη,he,hes⟩ := geom j z.val jlo zK
  have cnt : n+z.val ≤ j*B l := by rw [show n+z.val = j*B l-H from hlen]; omega
  have hExp : exposure A l j (n+z.val) (radius i) ≤ lossTail A i :=
    expo j (n+z.val) jtop cnt b.blocks b.requests
  have pos : 0 < prob b.trial.q (keep Ty) := physical_nomination_guard_pos z b r
  have eq : prob b.trial.q (keep Ty) = (tag hd l).w z := actual_nominal_guard_prior hd l b r z
  have plo : actualPublicDegreeFloor hd l ≤ prob b.trial.q (keep Ty) := by
    rw [eq]
    exact actual_public_degree_floor_le hd l z
  have rare : exposure A l j (n+z.val) (radius i) < prob b.trial.q (keep Ty) :=
    hExp.trans_lt (small.trans_le plo)
  refine ⟨rare,?_⟩
  intro O _ E F fallback hEF
  let ζ := 2*(reportPinDepth i:ℝ)*((z.val+1:ℕ):ℝ)/((2*(j*B l):ℕ):ℝ)
  have hζ : 0 ≤ ζ := by unfold ζ; positivity
  have bound := physical_nomination_guarded_emission (n:=n) z b r E F fallback hζ hEF hH hp
    hL hp₀ hs hdemand hη (he.trans hes) rare
  refine bound.trans ?_
  have p1 : exposure A l j (n+z.val) (radius i) / prob b.trial.q (keep Ty) ≤
      lossTail A i / actualPublicDegreeFloor hd l := by
    exact (div_le_div_of_nonneg_right hExp pos.le).trans
      (div_le_div_of_nonneg_left (by unfold lossTail; positivity)
        (actual_public_degree_floor_pos hd l) plo)
  have p2 := bg j n z.val H jtop (Nat.le_trans (Nat.le_add_right _ _) cnt) hn b r z R
    (true_nominal_root_mem r z) (trueNominalSiblings r z)
  let δ := (reportRemainderTol H (radius i)+reportSlotTol l j (radius i))/
    (p₀-reportSlotTol l j (radius i))
  have δ0 : 0 ≤ δ := by
    dsimp [δ]
    apply div_nonneg _ (sub_nonneg.mpr hη.le)
    unfold reportRemainderTol reportSlotTol
    have non : 0 ≤ radius i := b.radius
    positivity
  have δe : δ ≤ reportBufferEps l j H z.val (radius i) p₀ L := by
    unfold reportBufferEps
    apply le_add_of_nonneg_right
    change 0 ≤ (1+δ)*_
    positivity
  exact actual_d2_budget_collect (A:=A) hd hp jlo zK rates₀ δ0 δe (he.trans hes)
    he le_rfl p1 p2

end Response.ERLower.ReportFixed
#print axioms Response.ERLower.ReportFixed.actual_late_nomination_emission
