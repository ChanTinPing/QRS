module

public import SATEnergyTableSaving
public import SATEnergyRedrawTotal
public import SATEnergyFrameAccess
@[expose] public section

/-! Adding the per-owner tax caps is exactly a double count of the
socket entropy, once at each endpoint of every matched occurrence. -/
noncomputable section
open scoped Classical Topology
open Filter Finset MeasureTheory Response.ER Response.ER.Probe Response.SATGraph
namespace Response.SATModel.EnergyBridge.WindowTrace.Frame
open CensusReturn ReverseReport
variable {Y : Type} [Fintype Y] (s : Frame Y)
set_option maxHeartbeats 420000

def clGain (v : ReportLaw s.colours) :=
  rowGain (newSample s).garden.p (fun k : Fin 3 => fun i => s.clauseWord i k) v (fun _=>true)

def vrGain (v : ReportLaw s.colours) (x : s.V) :=
  rowGain (newSample s).garden.p (fun k : Fin (s.deg x) => fun y => s.typedWord x y k)
    v (fun _=>false)

def totalGain (v : ReportLaw s.colours) := s.u * s.clGain v + ∑ x,s.vrGain v x

theorem avg_card {X : Type} [Fintype X] [Nonempty X] (f : X → ℝ) :
    (Fintype.card X : ℝ) * avg (Probe.uniform X) f = ∑ i,f i := by
  change (Fintype.card X : ℝ) * (∑ i,(Fintype.card X : ℝ)⁻¹ * f i) = _
  rw [←mul_sum,←mul_assoc,mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),one_mul]

theorem incidenceTax (f : s.colours → ℝ) :
    (↑(s.u*3) : ℝ) * avg (newSample s).garden.p f =
      ∑ k : Fin (s.u*3),f (live s.l k) := by
  have h := avg_card (fun k : Fin (s.u*3) => f (live s.l k))
  rw [Fintype.card_fin] at h
  exact Eq.trans (congrArg ((↑(s.u*3) : ℝ) * ·)
    (avg_push (Probe.uniform (Fin (s.u*3))) (live s.l) f)) h

theorem clTax (f : s.colours → ℝ) :
    (↑s.u : ℝ) * avg (Probe.uniform (Fin s.u)) (fun i => ∑ k, f (s.clauseWord i k)) =
      ↑(s.u * 3) * avg (newSample s).garden.p f := by
  rw [s.incidenceTax]
  have h := avg_card (fun i => ∑ k, f (s.clauseWord i k))
  rw [Fintype.card_fin] at h
  rw [h,←Fintype.sum_prod_type' (fun i k => f (s.clauseWord i k))]
  exact Equiv.sum_comp finProdFinEquiv (fun k => f (live s.l k))

theorem vrTax (f : s.colours → ℝ) :
    (∑ x : s.V,avg (Probe.uniform (RowOf s.deg s.r x))
      (fun y => ∑ k, f (s.typedWord x y k))) =
      ↑(s.u*3) * avg (newSample s).garden.p f := by
  let g (y : s.V) := ∑ k, f (s.variableWord y k)
  have he (x : s.V) (y : RowOf s.deg s.r x) : (∑ k,f (s.typedWord x y k)) = g y.val :=
    Equiv.sum_comp (finCongr (congrArg Sigma.fst y.property).symm) (fun k => f (s.variableWord y.val k))
  have hx (x : s.V) : avg (Probe.uniform (RowOf s.deg s.r x)) (fun y => g y.val) =
      avg (Probe.uniform s.Fresh) (fun z => g (z.2.1 x)) :=
    (right_uniform s.deg s.r x (u:=s.u) (fun y => g y.val)).symm
  simp only [he,hx]
  rw [← Response.SATGraph.avg_sum (Probe.uniform s.Fresh) (fun z x => g (z.2.val x)),s.incidenceTax]
  have hy (z : s.Fresh) : (∑ x, g (z.2.val x)) = ∑ x, g x := Equiv.sum_comp z.2.val g
  simp only [hy,avg_const]
  unfold g
  rw [←Fintype.sum_sigma' (fun i k => f (s.variableWord i k))]
  exact Equiv.sum_comp (rightIndex s.deg s.l s.r s.matchCount).symm (fun k => f (live s.l k))

theorem total_cost (v : ReportLaw s.colours) (h : ReportLaw.Bary (newSample s).garden.p v) :
    (newSample s).garden.weakScore v =
      2 * (↑(s.u * 3) : ℝ) * symbolTax (newSample s).garden.p - s.totalGain v -
        ↑(s.u * 3) * edgePrice (newSample s).garden.p v := by
  let p := (newSample s).garden.p
  let f := fun i => -Real.log (p.w i)
  rw [s.census_price v h]
  unfold totalGain clGain vrGain rowGain
  rw [sum_sub_distrib]
  change s.u * s.clausePrice v + (∑ x,s.variablePrice v x) - ↑(s.u * 3)*edgePrice p v =
    2 * ↑(s.u * 3) * avg p f -
    (s.u * (avg (Probe.uniform (Fin s.u)) (fun i => ∑ k, f (s.clauseWord i k)) - s.clausePrice v) +
      ((∑ x : s.V,avg (Probe.uniform (RowOf s.deg s.r x))
        (fun y => ∑ k, f (s.typedWord x y k))) - ∑ x,s.variablePrice v x)) -
      ↑(s.u * 3) * edgePrice p v
  rw [mul_sub,s.clTax f,s.vrTax f]
  dsimp only [p]
  ring

#print axioms total_cost
end Response.SATModel.EnergyBridge.WindowTrace.Frame
end

/-! A variable dictionary entry is counted exactly once through any
owner of its public type. Degree and signs are never erased by this
reindexing. -/
noncomputable section
open scoped Classical Topology
open Filter Finset MeasureTheory Response.ER Response.ER.Probe Response.SATGraph
namespace Response.SATModel.EnergyBridge.WindowTrace
open ReverseReport CensusReturn

theorem reindex_word {B : Type} {n m : ℕ} (h : n = m) (g : Fin n → B) :
    (⟨n,g⟩ : CountedReport B) = ⟨m,fun i => g (finCongr h.symm i)⟩ := by
  subst m
  rfl

namespace Frame
variable {Y : Type} [Fintype Y] (s : Frame Y)
set_option maxHeartbeats 360000

def vForm (v : s.V) : CountedReport (Bool × Y) :=
  ⟨s.deg v,fun k => (s.variableWord v k).val⟩

def formSigns (w : CountedReport (Bool × Y)) : PublicType :=
  ⟨w.1,fun k => (w.2 k).1⟩

omit [Fintype Y] in
theorem owner_of (v : s.V) :
    formSigns (s.vForm v) = signType s.deg s.r v := by
  dsimp [formSigns,vForm,signType]
  simp only [s.variableWord_val]

omit [Fintype Y] in
theorem word_at_row (x : s.V) (y : RowOf s.deg s.r x) :
    s.vForm y.val = ⟨s.deg x,fun i => (s.typedWord x y i).val⟩ :=
  reindex_word (congrArg Sigma.fst y.property) (fun i => (s.variableWord y.val i).val)

omit [Fintype Y] in
theorem typed_count (x : s.V) (w : Fin (s.deg x) → Bool × Y)
    (hw : formSigns ⟨s.deg x,w⟩ = signType s.deg s.r x) :
    s.vrCount ⟨s.deg x,w⟩ =
      Nat.card {y : RowOf s.deg s.r x // ∀ i,(s.typedWord x y i).val = w i} := by
  have hh (y : s.V) (h : s.vForm y = ⟨s.deg x,w⟩) :
      signType s.deg s.r y = signType s.deg s.r x :=
    (s.owner_of y).symm.trans ((congrArg formSigns h).trans hw)
  have hc (y : RowOf s.deg s.r x) :
      s.vForm y.val = ⟨s.deg x,w⟩ ↔ ∀ i,(s.typedWord x y i).val = w i := by
    rw [s.word_at_row]
    exact ⟨fun h => congrFun (sigma_mk_injective h),
      fun h => congrArg (Sigma.mk (s.deg x)) (funext h)⟩
  let e : {y // s.vForm y = ⟨s.deg x,w⟩} ≃
      {y : RowOf s.deg s.r x // ∀ i,(s.typedWord x y i).val = w i} :=
    { toFun := fun y => ⟨⟨y.val,hh y.val y.property⟩,(hc _).mp y.property⟩
      invFun := fun y => ⟨y.val.val,(hc _).mpr y.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Nat.card_congr e

omit [Fintype Y] in
theorem clause_count (w : Fin 3 → Bool × Y) :
    s.clCount ⟨3,w⟩ =
      Nat.card {i : Fin s.u // ∀ k,(s.clauseWord i k).val = w k} := by
  refine Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl (Fin s.u)) fun i => ?_)
  exact ⟨fun h => congrFun (sigma_mk_injective h),fun h => congrArg (Sigma.mk 3) (funext h)⟩

#print axioms typed_count
end Frame

theorem block_lb {V : Type} [Fintype V] {T : Type} (s : V → T) (g : V → ℝ)
    (t : T) (N : ℕ) (a : ℝ)
    (h : ∀ i,s i = t → a ≤ (Nat.card {y // s y = s i}:ℝ) / N * g i)
    (hn : a ≠ 0 → ∃ i,s i = t) (hg : ∀ i,0 ≤ g i) :
    a ≤ (∑ i ∈ univ.filter (fun i => s i = t),g i) / N := by
  by_cases ha : a = 0
  · rw [ha]
    exact div_nonneg (sum_nonneg fun i _ => hg i) (Nat.cast_nonneg _)
  let R := univ.filter (fun i => s i = t)
  obtain ⟨i,hi⟩ := hn ha
  have h₀ : 0 < (R.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ i,hi⟩⟩)
  have h₁ (j : V) (hj : j ∈ R) : a ≤ (R.card : ℝ) / N * g j := by
    have hp := (mem_filter.mp hj).2
    have he := h j hp
    rw [hp,Nat.card_eq_fintype_card,Fintype.card_subtype] at he
    exact he
  have h₂ := sum_le_sum h₁
  rw [sum_const,nsmul_eq_mul,←mul_sum,div_mul_eq_mul_div,mul_div_assoc] at h₂
  exact le_of_mul_le_mul_left h₂ h₀

#print axioms block_lb
end Response.SATModel.EnergyBridge.WindowTrace
end

