module

public import SATEnergyOwnerCensus
public import SATEnergyEmpiricalOwners
@[expose] public section

noncomputable section
open scoped Classical Topology ENNReal
open Filter Finset MeasureTheory Response.ER Response.ER.Probe Response.SATGraph
namespace Response.SATModel.EnergyBridge.WindowTrace
open ReverseReport CensusReturn Boundary
set_option maxHeartbeats 480000
set_option maxRecDepth 5000
variable {d : ℕ} {e : LiteralEdgeReport d ↪ ℕ}

theorem Size.address (x : Size e) (j : SignedLiteralEdgeReport d) (h : e j.2 < x.m)
    (a : x.frame.colours) : x.letter a = some j ↔ a.val = encode e x.m j := by
  change decode e a.val = some j ↔ _
  rw [decode_eq,and_iff_right h,eq_comm]

theorem head_match {t : PublicType} (x : Size e) (w : ActiveWord d false t) :
    Frame.formSigns (rawRead (encode e x.m) ⟨t.1,w.val⟩) = t :=
  congrArg (Sigma.mk t.1) (active_type w)

namespace Frame
variable {Y J W : Type} [Fintype Y] [Fintype W] [Countable J]
    (s : Frame Y) (v : ReportLaw s.colours) (hb : ReportLaw.Bary (newSample s).garden.p v)
    (f : s.colours → Option J) (r : J → Bool × Y) (P : J → ℝ) (N : ℕ)
include hb

theorem vr_pos (i : s.V) : 0 ≤ s.vrGain v i :=
  ReverseReport.gain_nonneg (newSample s).garden.p (fun k : Fin (s.deg i) => fun y => s.typedWord i y k)
    v (fun _=>false) hb (newSample s).garden.hp

theorem cl_test (tags : W → Fin 3 → J) (ht : Function.Injective tags)
    (hd : ∀ t k b, f b = some (tags t k) ↔ b.val = r (tags t k))
    (hc : ∀ t k, fibreWeight f (newSample s).garden.p.w (some (tags t k)) = P (tags t k)) :
    finiteSaving tags (fun t => (s.clCount ⟨3,fun k => r (tags t k)⟩:ℝ)/N) P
      (fun _ => cutLaw f (v true)) ≤ (s.u:ℝ)/N*s.clGain v := by
  have hv := table_save (newSample s).garden.p (fun k : Fin 3 => fun i => s.clauseWord i k)
    v (fun _ => true) f tags (fun t => (s.clCount ⟨3,fun k => r (tags t k)⟩:ℝ)/N)
    P N (fun a : s.colours => a.val) r hb (newSample s).garden.hp
    Subtype.val_injective ht hd hc
    (fun t => congrArg (fun n : ℕ => (n:ℝ)/N) (s.clause_count (fun k => r (tags t k))))
  rw [Nat.card_eq_fintype_card,Fintype.card_fin] at hv
  exact hv

theorem vr_test (i : s.V) (tags : W → Fin (s.deg i) → J) (ht : Function.Injective tags)
    (hd : ∀ t k b, f b = some (tags t k) ↔ b.val = r (tags t k))
    (hc : ∀ t k, fibreWeight f (newSample s).garden.p.w (some (tags t k)) = P (tags t k))
    (hg : ∀ t,formSigns ⟨s.deg i,fun k => r (tags t k)⟩ = signType s.deg s.r i) :
    finiteSaving tags (fun t => (s.vrCount ⟨s.deg i,fun k => r (tags t k)⟩:ℝ)/N) P
      (fun _ => cutLaw f (v false)) ≤ (Nat.card (RowOf s.deg s.r i):ℝ)/N*s.vrGain v i := by
  exact table_save (newSample s).garden.p (fun k : Fin (s.deg i) => fun y => s.typedWord i y k)
    v (fun _ => false) f tags (fun t => (s.vrCount ⟨s.deg i,fun k => r (tags t k)⟩:ℝ)/N)
    P N (fun a : s.colours => a.val) r hb (newSample s).garden.hp
    Subtype.val_injective ht hd hc
    (fun t => congrArg (fun n : ℕ => (n:ℝ)/N) (s.typed_count i (fun k => r (tags t k)) (hg t)))
end Frame

namespace Witness
variable (x : Witness e)

def classGain (t : PublicType) : ℝ :=
  let s := x.toSize.frame
  (∑ i ∈ @Finset.filter s.V (fun v => signType s.deg s.r v = t) (fun _ => Classical.propDecidable _) univ,s.vrGain x.v i) / x.toSize.N

def clauseGain : ℝ := (x.toSize.frame.u : ℝ) / x.toSize.N * x.toSize.frame.clGain x.v

theorem vr_positive (i : x.toSize.frame.V) : 0 ≤ x.toSize.frame.vrGain x.v i :=
  x.toSize.frame.vr_pos x.v x.bary i

theorem cl_bound (S : Finset (ActiveWord d true clauseT)) (h : x.toSize.held S) :
    x.dictionary S ≤ x.clauseGain := by
  let s := x.toSize.frame
  exact s.cl_test (W:=↥S) x.v x.bary x.toSize.letter (encode e x.toSize.m)
    (fun j => column e j x.toSize.m x.toSize.N) x.toSize.N (fun t : S => t.val.val)
    (fun _ _ hx => Subtype.ext (Subtype.ext hx))
    (fun t k => x.toSize.address _ (h t k)) (fun t k => x.toSize.prior_eq _ (h t k))

theorem vr_bound_at (i : x.toSize.frame.V)
    (S : Finset (ActiveWord d false (signType x.toSize.frame.deg x.toSize.frame.r i)))
    (h : x.toSize.held S) :
    x.dictionary S ≤ (Nat.card (RowOf x.toSize.frame.deg x.toSize.frame.r i) : ℝ) /
      x.toSize.N * x.toSize.frame.vrGain x.v i := by
  let s := x.toSize.frame
  exact s.vr_test (W:=↥S) x.v x.bary x.toSize.letter (encode e x.toSize.m)
    (fun j => column e j x.toSize.m x.toSize.N) x.toSize.N i (fun t : S => t.val.val)
    (fun _ _ hx => Subtype.ext (Subtype.ext hx))
    (fun t k => x.toSize.address _ (h t k)) (fun t k => x.toSize.prior_eq _ (h t k))
    (fun t => head_match x.toSize t.val)

theorem vr_empty {t : PublicType}
    (h : ¬∃ i, signType x.toSize.frame.deg x.toSize.frame.r i = t)
    (w : ActiveWord d false t) : x.toSize.freq w = 0 := by
  let s := x.toSize.frame
  let u := rawRead (encode e x.toSize.m) ⟨t.1,w.val⟩
  have he : IsEmpty {i // s.vForm i = u} := ⟨fun i => h
    ⟨i.val,(s.owner_of i.val).symm.trans ((congrArg Frame.formSigns i.property).trans
      (head_match x.toSize w))⟩⟩
  change ((Nat.card {i // s.vForm i = u} : ℕ) : ℝ) / x.toSize.N = 0
  rw [Nat.card_of_isEmpty,Nat.cast_zero,zero_div]

theorem vr_bound {t : PublicType} (S : Finset (ActiveWord d false t)) (h : x.toSize.held S) :
    x.dictionary S ≤ x.classGain t := by
  let s := x.toSize.frame
  refine block_lb (signType s.deg s.r) (s.vrGain x.v) t x.toSize.N (x.dictionary S) ?_ ?_ x.vr_positive
  · intro i hi
    subst t
    exact x.vr_bound_at i S h
  · intro hx
    by_contra hn
    apply hx
    have hz := x.vr_empty hn
    simp [dictionary,finiteSaving,hz,finiteCost,cash]

#print axioms vr_bound
#print axioms cl_bound
end Witness
end Response.SATModel.EnergyBridge.WindowTrace
end

noncomputable section
open scoped Classical Topology ENNReal
open Filter Finset MeasureTheory Response.ER Response.ER.Probe Response.SATGraph
namespace Response.SATModel.EnergyBridge.WindowTrace
open ReverseReport CensusReturn Boundary
set_option maxHeartbeats 360000
set_option maxRecDepth 5000
variable {d : ℕ} {e : LiteralEdgeReport d ↪ ℕ} {F : Filter (Witness e)} [NeBot F] {Γ : SignedReports d}

theorem cl_only (hb : ∀ c j, posteriorBarycentre (Γ c : Measure _) j = signedActualEdgeLaw d {j}) :
    nativeTax d true clauseT - starCharge Γ true clauseT =
      3 * density * (countableEntropy (signedActualEdgeLaw d)).toReal -
        ∑' t, starCharge Γ true t := by
  have h := (savings_sum Γ true hb).tsum_eq
  rw [tsum_eq_single clauseT] at h
  · exact h
  · intro t ht
    have h₀ : IsEmpty (ActiveWord d true t) := ⟨fun w => ht (clause_active w)⟩
    have hz : nativeTax d true t = 0 := by
      rw [← (active_tax d true t).tsum_eq,tsum_empty]
    exact sub_eq_zero.mpr
      (le_antisymm (hz.le.trans (active_bounds Γ true t hb).1) (active_bounds Γ true t hb).2)

theorem cl_covered (hk : Tendsto Witness.key F threeCutoff)
    (hr : Tendsto Witness.reports F (𝓝 Γ)) :
    Covered F Witness.clauseGain
      (3 * density * (countableEntropy (signedActualEdgeLaw d)).toReal -
        ∑' t, starCharge Γ true t) := by
  have hb := price_bary hk hr
  rw [←cl_only hb]
  exact Covered.net _ (active_approx Γ true clauseT hb) fun S =>
    (Covered.of_limit (dictionary_limit hk hr (show 0 < clauseT.1 from by decide) S)).relax
      ((all_held hk S).mono fun x hx => x.cl_bound S hx)

theorem vr_covered (hk : Tendsto Witness.key F threeCutoff)
    (hr : Tendsto Witness.reports F (𝓝 Γ)) (t : PublicType) :
    Covered F (fun x => x.classGain t) (nativeTax d false t - starCharge Γ false t) := by
  have hb := price_bary hk hr
  by_cases ht : 0 < t.1
  · exact Covered.net _ (active_approx Γ false t hb) fun S =>
      (Covered.of_limit (dictionary_limit hk hr ht S)).relax
        ((all_held hk S).mono fun x hx => x.vr_bound S hx)
  have hz : nativeTax d false t = 0 := by
    have h₀ : IsEmpty (Fin t.1) := ⟨fun i => ht (Nat.zero_lt_of_lt i.isLt)⟩
    simp [nativeTax,taxOf]
  intro b hb'
  have hn := (active_bounds Γ false t hb).1
  refine Eventually.of_forall fun x => lt_of_lt_of_le (b:=0) (by linarith only [hb',hz,hn]) ?_
  exact div_nonneg (sum_nonneg fun i _ => x.vr_positive i) (Nat.cast_nonneg _)

theorem by_class {T : Type} (t : T) (S : Finset T) (a : ℝ) (ha : 0 ≤ a) :
    (∑ j ∈ S, if t = j then a else 0) ≤ a := by
  rw [sum_ite_eq]
  split
  · exact le_rfl
  · exact ha

omit [NeBot F] in
theorem Witness.sum_class (x : Witness e) (S : Finset PublicType) :
    (∑ t ∈ S,x.classGain t) ≤ (∑ i,x.toSize.frame.vrGain x.v i) / x.toSize.N := by
  simp only [classGain,←sum_div,sum_filter]
  rw [sum_comm]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine sum_le_sum fun i _ => ?_
  exact by_class (signType x.toSize.frame.deg x.toSize.frame.r i) S _ (x.vr_positive i)

theorem owners_covered (hk : Tendsto Witness.key F threeCutoff)
    (hr : Tendsto Witness.reports F (𝓝 Γ)) :
    Covered F (fun x => x.toSize.frame.totalGain x.v / x.toSize.N)
      (6 * density * (countableEntropy (signedActualEdgeLaw d)).toReal -
        ∑ s, ∑' t, starCharge Γ s t) := by
  let vars : Witness e → ℝ := fun x => (∑ i,x.toSize.frame.vrGain x.v i) / x.toSize.N
  let entropy : ℝ := (countableEntropy (signedActualEdgeLaw d)).toReal
  let bill : Bool → ℝ := fun s => ∑' t, starCharge Γ s t
  have hClass (S : Finset PublicType) : ∀ᶠ x : Witness e in F,
      (∑ t ∈ S, Witness.classGain x t) ≤ vars x :=
    Eventually.of_forall (fun x : Witness e => Witness.sum_class x S)
  have hTax : HasSum (fun t : PublicType => nativeTax d false t - starCharge Γ false t)
      (3 * density * entropy - bill false) :=
    savings_sum Γ false (price_bary hk hr)
  have hVars : Covered F vars (3 * density * entropy - bill false) :=
    Covered.series (I := PublicType) (X := Witness e) (F := F)
      (g := fun t x => Witness.classGain x t) (u := vars) hTax (vr_covered hk hr) hClass
  have hClause : Covered F Witness.clauseGain (3 * density * entropy - bill true) :=
    cl_covered hk hr
  have hTotals : (fun x : Witness e => Witness.clauseGain x + vars x) ≤ᶠ[F]
      (fun x : Witness e => x.toSize.frame.totalGain x.v / (x.toSize.N : ℝ)) := by
    apply Eventually.of_forall
    intro x
    change Witness.clauseGain x + vars x ≤ _
    dsimp only [Witness.clauseGain, Frame.totalGain, vars]
    rw [add_div, div_mul_eq_mul_div]
  change Covered F _ (6 * density * entropy - ∑ s, bill s)
  rw [Fintype.sum_bool]
  have hq (a b c : ℝ) : 6 * density * a - (b+c) =
      (3*density*a-b)+(3*density*a-c) := by ring
  rw [hq]
  exact (hClause.plus hVars).relax hTotals

#print axioms owners_covered
end Response.SATModel.EnergyBridge.WindowTrace
end

/-! The only remaining energy estimate in the compactness passage is a
one-sided test of the pairing charge. Each owner and word type has already
been accounted for in this comparison. -/
noncomputable section
open scoped Classical Topology ENNReal
open Filter MeasureTheory Response.ER Response.SATGraph
namespace Response.SATModel.EnergyBridge.WindowTrace
open ReverseReport CensusReturn Boundary

theorem moving_cost {I : Type} {F : Filter I} {u a : I → ℝ} {b : ℝ}
    (hu : Covered F u b) (ha : Tendsto a F (𝓝 1)) :
    Covered F (fun i => a i * u i) b := by
  intro c hc
  have h₀ : Tendsto (fun i => c / a i) F (𝓝 (c/1)) := tendsto_const_nhds.div ha one_ne_zero
  have h₁ := h₀.eventually (gt_mem_nhds (show c / 1 < (c+b)/2 by linarith))
  filter_upwards [h₁,ha.eventually (lt_mem_nhds zero_lt_one),hu ((c+b)/2) (by linarith)]
    with i hi hi' hi'' using (div_lt_iff₀' hi').mp (hi.trans hi'')

theorem cost_arith (d u N g t e w : ℝ) (hu : 0<u) (hn : 0<N)
    (hw : w = 2*(u*3)*t-g-(u*3)*e) :
    d/(u/N)*(g/N)+(3*d)*e+6*d*(-t) = -(w*d/u) := by
  rw [hw]
  field_simp
  ring

variable {d : ℕ} {e : LiteralEdgeReport d ↪ ℕ} {F : Filter (Witness e)} [NeBot F] {Γ : SignedReports d}
set_option maxHeartbeats 430000
set_option maxRecDepth 5000

def PairFirst (e : LiteralEdgeReport d ↪ ℕ) : Prop :=
  ∀ (F : Filter (Witness e)) [NeBot F] (Γ : SignedReports d),
    Tendsto Witness.key F threeCutoff → Tendsto Witness.reports F (𝓝 Γ) →
    ∀ η : ℝ, 0 < η → ∀ᶠ x in F, pairCharge Γ - η ≤ edgePrice x.toSize.F.sampler.p x.v

theorem Frame.price_arith {Y : Type} [Fintype Y] (s : Frame Y) (v : ReportLaw s.colours)
    (hb : ReportLaw.Bary (newSample s).garden.p v) (N : ℕ) (hN : 0 < N) :
    density / (s.u / (N : ℝ)) * (s.totalGain v / N) +
      (3*density) * edgePrice (newSample s).garden.p v +
      6*density * (-symbolTax (newSample s).garden.p) = -((newSample s).garden.weakScore v * density / s.u) := by
  have hx := s.total_cost v hb
  rw [Nat.cast_mul,Nat.cast_ofNat] at hx
  exact cost_arith density s.u N (s.totalGain v) (symbolTax (newSample s).garden.p)
    (edgePrice (newSample s).garden.p v)
    ((newSample s).garden.weakScore v) (Nat.cast_pos.mpr (NeZero.pos _))
    (Nat.cast_pos.mpr hN) hx

omit [NeBot F] in
theorem Witness.price_identity (x : Witness e) (hN : 0 < x.toSize.N) :
    density / (x.toSize.frame.u / (x.toSize.N : ℝ)) *
      (x.toSize.frame.totalGain x.v / x.toSize.N) +
      (3*density) * edgePrice x.toSize.F.sampler.p x.v +
      6*density * (-symbolTax x.toSize.F.sampler.p) = -x.cost := by
  exact x.toSize.frame.price_arith x.v x.bary x.toSize.N hN

theorem price_usc (hk : Tendsto Witness.key F threeCutoff)
    (hr : Tendsto Witness.reports F (𝓝 Γ))
    (hp : ∀ η : ℝ, 0 < η → ∀ᶠ x in F,
      pairCharge Γ - η ≤ edgePrice x.toSize.F.sampler.p x.v) :
    ∀ η : ℝ, 0 < η → ∀ᶠ x in F, x.cost ≤ countableFee Γ + η := by
  let H := (countableEntropy (signedActualEdgeLaw d)).toReal
  have he : Covered F (fun x => edgePrice x.toSize.F.sampler.p x.v) (pairCharge Γ) := by
    intro b hb
    filter_upwards [hp ((pairCharge Γ-b)/2) (by linarith)] with x hx using by linarith
  have ht : Covered F (fun x => -symbolTax x.toSize.F.sampler.p) (-H) := by
    intro b hb
    filter_upwards [tax_usc hk (ε:=(-H-b)/2) (by linarith)] with x hx
    unfold H at *
    linarith
  have hU : Tendsto (fun x : Witness e =>
      density / (x.toSize.frame.u / (x.toSize.N:ℝ))) F (𝓝 1) := by
    have hm := cost_curve (fun x : Witness e=>x.toSize.m) (fun x=>x.toSize.D)
      (fun x=>x.toSize.N) (fun m n => (MacroN d e m n:ℝ)/n) density (macro_filter e) hk
    exact (div_self density_pos.ne' ▸ (tendsto_const_nhds.div hm density_pos.ne' :
      Tendsto (fun x => density / ((MacroN d e x.toSize.m x.toSize.N:ℝ) / x.toSize.N))
        F (𝓝 (density/density))))
  have h₁ := ((moving_cost (owners_covered hk hr) hU).plus
    (he.scale (r:=3*density) (by exact mul_pos (by norm_num) density_pos))).plus
    (ht.scale (r:=6*density) (by exact mul_pos (by norm_num) density_pos))
  have hi : Covered F (fun x => -x.cost) (-countableFee Γ) := by
    have heq : -countableFee Γ =
        6 * density * H - (∑ s, ∑' t,starCharge Γ s t) + 3*density * pairCharge Γ +
          6*density * (-H) := by unfold countableFee; ring
    rw [heq]
    refine h₁.relax ?_
    have hn := hk.eventually (cutoff_event (P:=fun _ N => 0 < N)
      (Eventually.of_forall fun _=>eventually_gt_atTop 0))
    exact hn.mono fun x hx => (x.price_identity hx).le
  intro η hη
  filter_upwards [hi (-countableFee Γ-η) (by linarith)] with w hw using by linarith

def ReadFirst (e : LiteralEdgeReport d ↪ ℕ) : Prop :=
  ∀ (F : Filter (Witness e)) [NeBot F] (Γ : SignedReports d),
    Tendsto Witness.key F threeCutoff → Tendsto Witness.reports F (𝓝 Γ) →
    CountableBayes d Γ

theorem passage_of_read_pair (h : ReadFirst e) (g : PairFirst e) : Passage e :=
  fun F _ Γ hk hr => ⟨h F Γ hk hr,price_usc hk hr (g F Γ hk hr)⟩

#print axioms price_usc
#print axioms passage_of_read_pair
end Response.SATModel.EnergyBridge.WindowTrace
end

