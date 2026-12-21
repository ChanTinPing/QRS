module

public import ERResidualWeights
public import ERResidualSocket
@[expose] public section

/-! Use the actual typed frequency estimate with the correlated
individual price on the same selected graph and its transcript. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Finset Response.ER Response.ER.Profile Response.ER.Probe
open Response.SATGraph hiding Slots
open PortPool ReportFixed MeasureTheory
open scoped Classical Topology BoundedContinuousFunction

variable {A : Type} [Fintype A]
local instance : MeasurableSpace (Channel A) := borel _
local instance : BorelSpace (Channel A) := ⟨rfl⟩
open Response.ER.Pins

variable [Nonempty A] {l k n m h : ℕ} {d r : ℝ} {hd : 0 < d} {π : Stars l A k} {rev : A → A}
  [Nonempty (Slots (n*B l))] [NeZero (2*h)]
  (b : Buffer hd π rev n m h r) (T : ℕ) [NeZero T] (a : A →₀ ℕ) (g : (Channel A) →ᵇ ℝ)

def returnRead :=
  nominated b.trial T socketAt (fun _ t o q =>
    socketPrice hd π rev a g t (graphChannel b.trial o q))

def frequencyFee (A : Type) [Fintype A] (n h : ℕ) (η p₀ δ : ℝ) :=
  (Fintype.card A:ℝ) * Real.sqrt (2*h:ℕ) / (2*h:ℕ) + (η + η)/(p₀ - η) +
    (Real.sqrt (n:ℝ))⁻¹ + 2 * δ / (1-δ)

omit [Nonempty A] [Nonempty (Slots (n*B l))] [NeZero (2*h)] in
theorem groupRate_eq (x : b.trial.Hidden) (t : FactoryPort l) :
    groupRate b.trial socketAt x t = visibleHoleFraction b t x := by
  unfold groupRate visibleHoleFraction
  congr 2
  ext s
  simp only [tagGroup,mem_filter]
  rfl

theorem return_bound
    {η p₀ δ : ℝ} (hp₀ : ∀ a, p₀ ≤ (marginal hd π).w a) (hη : η < p₀)
    (hn : 0 ≤ η) (hh : 0 < h) (hscale : r ≤ (h:ℝ)*η)
    (hδ : exposure A l n m r ≤ δ) (hδ' : δ < 1) :
    |returnRead b T a g - newRead b.trial (tapes π 0) starTags (portLayout l) hd π T a g| ≤
      (Fintype.card (FactoryPort l):ℝ) * (socketCap hd π rev a g * frequencyFee A n h η p₀ δ) := by
  let f := fun (t : FactoryPort l) (o : PhysicalRecord T (Fin n → Z l) (Slots (n*B l)) A)
    (q : Probe.Law (Input l A k n)) => socketPrice hd π rev a g t (graphChannel b.trial o q)
  have hh' : ∀ t o q, |f t o q| ≤ socketCap hd π rev a g :=
    fun t _ _ => socket_bounded hd π rev a g t _
  have fixed : newRead b.trial (tapes π 0) starTags (portLayout l) hd π T a g =
      ∑ t, avg b.trial.original (fun x => socketWeight hd t * recordTest b.trial T f t x) := by
    rw [physical_new,← fixed_weights b.trial T f]
    apply congrArg (physicalRead b.trial T b.trial.original)
    funext o q
    exact socket_price_sum hd π rev a g _
  rw [fixed,returnRead,return_weights b.trial T socketAt f (tapes π 0) starTags (portLayout l),
    ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  let C := socketCap hd π rev a g * frequencyFee A n h η p₀ δ
  refine (sum_le_sum (g := fun _ => C) (fun t _ => ?_)).trans_eq ?_
  · simp_rw [groupRate_eq]
    exact actual_buffer_root_price b t (recordTest b.trial T f t) hp₀ hη hn hh hscale hδ hδ'
      (socket_cap_nonneg hd π rev a g) (record_bound b.trial T f hh' t)
  · simp [C]

#print axioms return_bound
end Response.ERLower.Macro
