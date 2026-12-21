module

public import ERPoolSheet
public import ERFixedBlock
@[expose] public section

/-! The finite pool estimate removes the matching and the reveal
history from the limiting test. At any fixed alphabet and depth
the loss is negligible, also for classes tending to zero mass. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Finset Response.ER Response.ER.Profile Response.ER.Probe Response.SATGraph PortPool
open scoped Classical Topology

variable {d : ℝ} {k : ℕ} (hd : 0 < d)

include hd in
theorem overhead_limit (l r b : ℕ) {J : ℕ → ℕ} (sm : Small d (fun _ => l) J) :
    Tendsto (fun i => PortPool.overhead b l r (M d l i) (J i)) atTop (𝓝 0) := by
  let c : ℝ := ((2*r:ℝ)+1) * ((l:ℝ)+1)
  have ht : Tendsto host atTop atTop :=
    tendsto_atTop.2 fun n => (eventually_ge_atTop n).mono fun i hi => by unfold host; omega
  have inv : Tendsto (fun i => (host i:ℝ)⁻¹) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.comp ht).inv_tendsto_atTop
  have num : Tendsto (fun i => bill l r (J i)/(host i:ℝ)) atTop (𝓝 0) := by
    have t := (inv.const_mul c).add ((sizes sm).1.const_mul 2)
    rw [mul_zero,mul_zero,add_zero] at t
    refine t.congr fun i => ?_
    dsimp only [bill,c]
    ring
  have den := density hd (fun _ => l) (sizes sm).2.1
  have t := (num.div den hd.ne').const_mul (2*b*growth l r)
  rw [zero_div,mul_zero] at t
  refine t.congr fun i => ?_
  have ne : (host i:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne (host i)
  dsimp only [PortPool.overhead,Pi.div_apply]
  rw [div_div_div_cancel_right₀ ne]
  ring

variable (H : ℕ → ℕ → ℕ)
    {A : ℕ → Type} [∀ l, Fintype (A l)] (rev : ∀ l, A l → A l)
    {X : ∀ l i, (I d l i → Z l) → Type} [∀ l i z, Fintype (X l i z)]
    (μ : ∀ l i z, Probe.Law (X l i z))
    (sheet : ∀ l i z, X l i z → Sheet (A l) (M d l i) k)

def poolLaw (l i : ℕ) (z : I d l i → Z l) :=
  mix (μ l i z) (fun x => (sheet l i z x).run)

def poolTest (l i r : ℕ) :=
  avg (tensor (q hd l i)) (fun z => avg (μ l i z) (fun x =>
    sheetTest (K:=fun _ => l) (d:=d) (i:=i) z (sheet l i z x) (rev l) (H l i) r))

def PoolDecay :=
  ∀ ε > 0, ∃ r : ℕ, ∀ᶠ l in atTop, ∀ᶠ i in atTop, poolTest hd H rev μ sheet l i r ≤ ε

theorem pool_bound (hr : ∀ l, Function.Involutive (rev l)) (l i r : ℕ) :
    rootTest hd H (poolLaw μ sheet) l i r ≤ poolTest hd H rev μ sheet l i r +
      PortPool.overhead (Fintype.card (A l)) l r (M d l i) (H l i) := by
  unfold rootTest poolLaw
  simp only [avg_mix]
  refine (Probe.mono _ fun z => Probe.mono _ fun x =>
    sheet_bound (K:=fun _ => l) (d:=d) (i:=i) z (sheet l i z x) (hr l) (H l i) r).trans_eq ?_
  simp only [Probe.add,avg_const,poolTest]

theorem decay_of_pool (hr : ∀ l, Function.Involutive (rev l))
    {a : ℝ} (ha : 1/2 ≤ a) (lt : a < 1)
    (reserve : ∀ᶠ l in atTop, ∀ᶠ i in atTop, (H l i:ℝ) ≤ (host i:ℝ)^a)
    (tail : PoolDecay hd H rev μ sheet) :
    Decay hd H (poolLaw μ sheet) := by
  intro ε he
  obtain ⟨r,h⟩ := tail (ε/2) (half_pos he)
  refine ⟨r,?_⟩
  filter_upwards [reserve,h] with l small pass
  have sm := reserve_small_of_blocks hd (K:=fun _ => l) ha lt small
    ((eventually_ge_atTop (B l ^ 2)).mono fun i hi => by unfold host; omega)
  filter_upwards [pass,(overhead_limit hd l r (Fintype.card (A l)) sm).eventually
    (gt_mem_nhds (half_pos he))] with i hi h'
  exact (pool_bound hd H rev μ sheet hr l i r).trans
    ((add_le_add hi h'.le).trans_eq (add_halves ε))

#print axioms decay_of_pool
end Response.ERLower.Macro
