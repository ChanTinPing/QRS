module

public import ERGridApprox
public import ERChartPaid
public import Response.ERLower.LowContraction
@[expose] public section

/-! Finite contractions with open second-moment tests transfer to every
balanced fixed point by continuity of the full Poisson update. -/
noncomputable section
namespace Response.ERLower.Chart
open MeasureTheory Finset Filter Response.ER QRSColour Response.ER.Probe
open scoped Classical Topology

variable {k n : ℕ} {d : ℝ} (hk : 2 ≤ k)

def squared (a : Fin k) : C(T k,ℝ) :=
  ⟨fun t => (t.2.val a)^2,(Mask.hard_cont a).pow 2⟩

def moment (μ : ProbabilityMeasure (T k)) (a : Fin k) :=
  (k:ℝ) * (∫ t, squared a t ∂μ.toMeasure)

theorem moment_cont (a : Fin k) : Continuous (fun μ => moment μ a) :=
  continuous_const.mul (read_cont (squared a).continuous)

namespace Grid
variable (G : Grid k)

def post (x : G.X) : Channel.Letter k := ⟨_,(G.hard x).property.1,(G.hard x).property.2⟩
def pre (j : G.D) := WordKernel.prior hk (G.base j)
def bare (j : G.D) := (G.base j).val

theorem mean (j : G.D) : meanLetter (G.v j) G.post = G.pre hk j := by
  have ext (p q : Channel.Letter k) (e : p.p = q.p) : p = q := by
    cases p
    cases q
    congr
  exact ext _ _ (funext (G.cal j))

theorem mom (a : Fin k) :
    moment G.law a = (k:ℝ) * avg G.joint (fun z => ((G.post z.2).p a)^2) := by
  rw [moment,G.read]
  rfl

theorem word_eq (n : ℕ) (y : Fin n → G.D × G.X) :
    oldWord (symmetricFamily hk (Chart.u k)).letter (G.point ∘ y) =
      word (G.pre hk) (Prod.fst ∘ y) := symmetric_word hk _

end Grid

theorem contraction {P : ER.Law} {μ : ProbabilityMeasure (T k)}
    (hd : 0 < d) (hw : wild P ≤ 1/((k:ℝ)-1))
    (h : Balanced P μ) (hp : Push hk d μ μ) {A : Set ℝ} (op : IsOpen A)
    (good : ∀ a, moment μ a ∈ A) (f : C(T k,ℝ)) (hf : ∀ t, 0 ≤ f t)
    {c : ℝ} (hc : c < 1)
    (finite : ∀ G : Grid k, avg G.u G.bare ≤ 1/((k:ℝ)-1) → (∀ a, moment G.law a ∈ A) →
      updateRead hk d f G.law ≤ c * (∫ t, f t ∂G.law.toMeasure)) :
    ∀ᵐ t ∂μ.toMeasure, f t = 0 := by
  obtain ⟨G,hG,lim⟩ := approximate h
  have tail : ∀ᶠ i in atTop, ∀ a, moment (G i).law a ∈ A :=
    eventually_all.mpr fun a => (((moment_cont a).tendsto μ).comp lim).eventually
      (op.mem_nhds (good a))
  have step := le_of_tendsto_of_tendsto
    (((updateRead_cont hk hd f).tendsto μ).comp lim)
    ((((read_cont f.continuous).tendsto μ).comp lim).const_mul c)
    (tail.mono fun i hi => finite (G i) ((hG i).trans_le hw) hi)
  have eq : updateRead hk d f μ = (∫ t, f t ∂μ.toMeasure) := hp f
  rw [eq] at step
  apply (integral_eq_zero_iff_of_nonneg hf (Mask.int μ f.continuous)).mp
  apply le_antisymm _ (integral_nonneg hf)
  by_contra! pos
  exact (mul_lt_of_lt_one_left pos hc).not_ge step

#print axioms contraction
end Response.ERLower.Chart
