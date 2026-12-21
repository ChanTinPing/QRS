module

public import SATEnergyHonestReply
public import SATEnergyActualEnvelopes
@[expose] public section

/-! A finite table of hidden bit patterns at a fixed bare star
or edge. The normalized component laws are genuine on null letters
as well. The unnormalized physical price is unaffected by that choice. -/
noncomputable section
open scoped Classical Topology ENNReal
open Finset MeasureTheory Response.SATGraph Filter Real
namespace Response.SATModel.ReverseReport.Cavity
open EnergyBridge Reveal
variable {I J : Type} [Fintype I] [Countable J] {d n : ℕ} {Γ : SignedReports d}
  {p : J → ℝ} {W : J → Fin n → L d} {side : Fin n → Bool}
  {a : I → ℝ} {Z : Cube d n → ℝ}
set_option maxHeartbeats 400000

def wholeCost (Γ : SignedReports d) (side : Fin n → Bool) (w : Fin n → L d) :=
  ∑ i, unitCost Γ (side i) (w i)

def actualInfo (h : CountableFixed d Γ) (side : Fin n → Bool) (W : I → Fin n → L d)
    (a : I → ℝ) := info a (fun i => repLaw h.reply side (W i))

omit [Countable J] in
theorem canonical_envelope
    (he : Envelope (base Γ side) p (fun j => readings portPrior (W j)) Z)
    (hp : ∀ j,p j ≠ 0 → ∀ i,0 < portPrior (W j i)) :
    Envelope (base Γ side) p (fun j => canonicalWord (W j)) Z := by
  refine ⟨he.prob,fun j => ae_of_all _ fun q => prod_nonneg fun _ _ => canonical_nn _ _,
    fun _ => (canonicalWord_cont _).aestronglyMeasurable,?_,he.int,he.price⟩
  filter_upwards [he.mix] with q hq
  refine hq.congr_fun fun j => ?_
  by_cases hj : p j = 0
  · simp [hj]
  rw [canonicalWord_active (hp j hj)]

theorem emission_cont (a : I → ℝ) (W : I → Fin n → L d) :
    Continuous (emission a W canonicalWord) :=
  continuous_finsetSum _ fun _ _ => continuous_const.mul (canonicalWord_cont _)

theorem emission_int (Γ : SignedReports d) (side : Fin n → Bool)
    (a : I → ℝ) (W : I → Fin n → L d) :
    Integrable (fun q => cash (emission a W canonicalWord q)) (base Γ side) :=
  (Real.continuous_mul_log.comp (emission_cont _ _)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem emission_charge (h : CountableFixed d Γ) (side : Fin n → Bool)
    (W : I → Fin n → L d) (ha : ∀ i,0 ≤ a i) (hone : ∑ i,a i = 1) :
    (∫ q, cash (emission a W canonicalWord q) ∂base Γ side) =
      (∑ i,a i * wholeCost Γ side (W i)) - actualInfo h side W a := by
  have hu := (emission_channel h side W).mixture_cash ha hone
    (fun i => (Real.continuous_mul_log.comp (canonicalWord_cont _)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (emission_int Γ side a W)
  simp_rw [word_cost h] at hu
  exact hu

def edgeSide (k : Fin 2) := !finTwoEquiv k
def edgePrice (Γ : SignedReports d) (j : L d) :=
  cross (Pair.law Γ) (mixture portPrior (dup d)) (readings portPrior (dup d j))

theorem edge_local (h : CountableFixed d Γ) (j : I → L d) (hj : Function.Injective j)
    (ha : ∀ i,0 ≤ a i) (hone : ∑ i,a i = 1) (hl : ∀ i,a i ≠ 0 → portPrior (j i) ≠ 0) :
    (∑ i,a i * wholeCost Γ edgeSide (dup d (j i))) -
      actualInfo h edgeSide (fun i => dup d (j i)) a + hrow a ≤
        ∑ i,a i * (edgePrice Γ (j i) - log (portPrior (j i))) := by
  let w := fun i => dup d (j i)
  have he : Envelope (base Γ edgeSide) portPrior (fun j => canonicalWord (dup d j))
      (mixture portPrior (dup d)) := canonical_envelope (W:=dup d) (pair_envelope h)
        (fun j h _ => lt_of_le_of_ne (prior_bounds j).1 h.symm)
  have ht := emission_channel h edgeSide w
  have H := he.socket_le j hj ha hone hl ht.int ht.integral_one
    (emission_int Γ edgeSide a w)
  have eq : emission a j (fun j => canonicalWord (dup d j)) = emission a w canonicalWord := rfl
  rw [eq,emission_charge h edgeSide w ha hone] at H
  refine H.trans_eq (sum_congr rfl fun i _ => ?_)
  by_cases hi : a i = 0
  · simp [hi]
  rw [canonicalWord_active (w:=dup d (j i)) (fun _ => lt_of_le_of_ne (prior_bounds _).1 (hl i hi).symm)]
  rfl

#print axioms emission_charge
#print axioms edge_local
end Response.SATModel.ReverseReport.Cavity
end

/-! A report set for a word of incoming labels. Membership is
existential, so no measurable selection of an infinite label is used. -/
noncomputable section
open scoped Classical Topology ENNReal
open Finset MeasureTheory Response.SATGraph Filter Real
namespace Response.SATModel.ReverseReport.Cavity
open EnergyBridge Reveal
variable {d n : ℕ} {Γ : SignedReports d}
set_option maxHeartbeats 450000

def tags (s : Bool) (w : Fin n → L d) := fun i => tag s (w i)
def block (s : Bool) (a : Fin n → Tag d s) : Set (Cube d n) :=
  {q | ∃ w, tags s w = a ∧ ∀ i, gives (w i) (q i)}

theorem block_meas (s : Bool) (a : Fin n → Tag d s) :
    MeasurableSet (block s a) := by
  unfold block
  rw [Set.ofPred_exists]
  refine MeasurableSet.iUnion fun w => ?_
  by_cases hh : tags s w = a
  · simp only [hh,true_and,Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => (gives_meas _).preimage (measurable_pi_apply _)
  simp [hh]

theorem reading_support (w : Fin n → L d) (q : Cube d n)
    (hq : readings portPrior w q ≠ 0) : ∀ i, gives (w i) (q i) := by
  intro i he
  exact hq (prod_eq_zero (mem_univ i) (by simp [he]))

theorem block_read (h : CountableBayes d Γ) (s : Bool) (t : PublicType)
    (a : Fin t.1 → Tag d (!s)) (w : words d t) (hw : raw d s t w ≠ 0) :
    (∫ q in block (!s) a, readings portPrior w q ∂sheet (visits Γ s t)) =
      if tags (!s) w = a then (1:ℝ) else 0 := by
  let _ : IsProbabilityMeasure (sheet (visits Γ s t)) := by unfold sheet; infer_instance
  have hp := positive_prior s t w (fun e => hw (by simp [raw,e]))
  have hq : (∫ q,readings portPrior w q ∂sheet (visits Γ s t)) = 1 :=
    readings_integral (visits Γ s t) _ w hp (fun i j => congrArg ENNReal.toReal (h.bary _ j))
  rw [← integral_indicator (block_meas _ _)]
  split
  next he =>
    refine (integral_congr_ae ?_).trans hq
    exact ae_of_all _ fun q => by
      by_cases hx : readings portPrior w q = 0
      · simp [Set.indicator,hx]
      exact Set.indicator_of_mem (show q ∈ block (!s) a from ⟨w,he,reading_support w q hx⟩) _
  next he =>
    refine (integral_congr_ae (g:=fun _ => (0:ℝ)) ?_).trans (by simp)
    have hu : ∀ᵐ q ∂sheet (visits Γ s t),
      ∀ x y : words d t, (∀ i, gives (x i) (q i)) → (∀ i, gives (y i) (q i)) →
        tags (!s) x = tags (!s) y := one_tag_pi h (!s) t.1
    filter_upwards [hu] with q hu
    by_cases hm : q ∈ block (!s) a
    · rw [Set.indicator_of_mem hm]
      obtain ⟨y,hy,hy'⟩ := hm
      by_contra hx
      exact he ((hu w y (reading_support w q hx) hy').trans hy)
    exact Set.indicator_of_notMem hm _

theorem block_mass (h : CountableBayes d Γ) (hf : FreshTags) (s : Bool) (t : PublicType)
    (a : Fin t.1 → Tag d (!s)) :
    (∫ q in block (!s) a,mixture (raw d s t) id q ∂sheet (visits Γ s t)) =
      (typeRate d s t * ∏ i,tagMass (d:=d) (!s) (a i)).toReal := by
  rw [← hf d s t a]
  have hk (w : words d t) :
      (if tags (!s) w = a then wordRate d s t w else 0) ≠ ∞ := by
    split
    · exact native_word_lt d s t w
    exact ENNReal.zero_ne_top
  have hm := (star_envelope h.fixed s t).1.restrict_mass (S:=block (!s) a)
  rw [← hm.tsum_eq]
  change _ = (∑' w : words d t, if tags (!s) w = a then wordRate d s t w else 0).toReal
  rw [ENNReal.tsum_toReal_eq hk]
  refine tsum_congr fun w => ?_
  by_cases hw : raw d s t w = 0
  · rw [hw,zero_mul]
    change 0 = (if tags (!s) w = a then wordRate d s t w else 0).toReal
    split
    · exact hw.symm
    exact ENNReal.toReal_zero.symm
  rw [block_read h s t a w hw]
  split <;> simp [raw]

#print axioms block_read
#print axioms block_mass
end Response.SATModel.ReverseReport.Cavity
end

/-! Single-star entropy inequality for the true countable fixed replies.
All constants are computed under the common dominating product law. -/
noncomputable section
open scoped Classical Topology ENNReal
open Finset MeasureTheory Response.SATGraph Filter Real
namespace Response.SATModel.ReverseReport.Cavity
open EnergyBridge Reveal
variable {I : Type} [Fintype I] {d : ℕ} {Γ : SignedReports d} {a : I → ℝ}
set_option maxHeartbeats 600000

def up (s : Bool) (t : PublicType) (_ : Fin t.1) := !s

def starPrice (Γ : SignedReports d) (s : Bool) (t : PublicType) (w : words d t) :=
  cross (sheet (visits Γ s t)) (mixture (raw d s t) id) (readings portPrior w)

theorem active_row {s : Bool} {t : PublicType} {w : words d t} (h : raw d s t w ≠ 0) :
    ∀ i,0 < portPrior (w i) := positive_prior s t w (fun e => h (by simp [raw,e]))

theorem star_local (h : CountableBayes d Γ) (hf : FreshTags) (s : Bool) (t : PublicType)
    (W : I → words d t) (ℓ : Fin t.1 → Tag d (!s))
    (ha : ∀ i,0 ≤ a i) (hone : ∑ i,a i = 1)
    (hl : ∀ i,a i ≠ 0 → raw d s t (W i) ≠ 0)
    (ht : ∀ i,a i ≠ 0 → tags (!s) (W i) = ℓ)
    (hr : 0 < (typeRate d s t * ∏ i,tagMass (d:=d) (!s) (ℓ i)).toReal) :
    (∑ i,a i * starPrice Γ s t (W i)) ≤
      (∑ i,a i * wholeCost Γ (up s t) (W i)) - actualInfo h.fixed (up s t) W a +
      log (typeRate d s t * ∏ i,tagMass (d:=d) (!s) (ℓ i)).toReal := by
  let T := up s t
  let m := mixture (raw d s t) id
  have he : Envelope (base Γ T) (raw d s t) canonicalWord m :=
    canonical_envelope (W:=id) (star_envelope h.fixed s t).1 (fun _ hw => active_row hw)
  have ht' := emission_channel h.fixed T W
  have hb : ∀ᵐ q ∂base Γ T, emission a W canonicalWord q ≠ 0 → q ∈ block (!s) ℓ := by
    refine ae_of_all _ fun q hq => ?_
    obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero hq
    obtain ⟨hai,hqi⟩ := mul_ne_zero_iff.mp hi
    rw [canonicalWord_active (active_row (hl i hai))] at hqi
    exact ⟨W i,ht i hai,reading_support (W i) q hqi⟩
  have H := he.star_le W ha hone hl ht'.int ht'.integral_one (emission_int Γ T a W)
    hr (block_meas (!s) ℓ) (block_mass h hf s t ℓ).le hb
  rw [emission_charge h.fixed T W ha hone] at H
  refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) H
  by_cases hi : a i = 0
  · simp [hi]
  rw [canonicalWord_active (active_row (hl i hi))]
  rfl

#print axioms star_local
end Response.SATModel.ReverseReport.Cavity
end
