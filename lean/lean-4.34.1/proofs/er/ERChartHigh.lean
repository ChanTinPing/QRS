module

public import ERGridContraction
public import Response.ERLower.QRSColourHighEndpoint
@[expose] public section

/-! The high-information test forces almost sure pure reports. -/
noncomputable section
namespace Response.ERLower.Chart
open MeasureTheory Finset Filter Response.ER QRSColour Response.ER.Probe
open scoped Classical Topology

variable {k n : ℕ} {d : ℝ} (hk : 2 ≤ k)

def highTest (k : ℕ) : C(T k,ℝ) :=
  ⟨fun t => highSignal ((col k).letter t),
   continuous_finsetSum _ fun a _ => ((Mask.hard_cont a).mul
     (continuous_const.sub (Mask.hard_cont a))).sqrt⟩

theorem high_nn (t : T k) : 0 ≤ highTest k t :=
  sum_nonneg (s:=univ) (f:=highMark ((col k).letter t)) fun _ _ => Real.sqrt_nonneg _

theorem Grid.high_degree (G : Grid k) (n : ℕ) :
    (∫ y, paid hk n (highTest k) y ∂iid G.law n) =
      degreeHigh n G.joint (G.post ∘ Prod.snd) (G.pre hk ∘ Prod.fst) := by
  rw [G.iid_read, degreeHigh,← avg_finite_sum]
  refine sum_congr rfl fun y _ => congrArg ((Probe.iid G.joint (Fin n)).w y * ·) ?_
  let z := G.point ∘ y
  change ratio hk z * ∑ a, highMark ((col k).letter (out hk n z)) a = _
  rw [mul_sum]
  refine sum_congr rfl fun a _ => ?_
  change ratio hk z * highMark ((col k).letter (out hk n z)) a =
    rawHighCharge (oldWord (col k).letter z) (word (G.pre hk) (Prod.fst ∘ y)) a
  rw [← G.word_eq hk]
  exact weighted_high_signal (oldWord (col k).letter z)
    (oldWord (symmetricFamily hk (Chart.u k)).letter z) a

theorem Grid.high_step (G : Grid k) (hk' : 256 ≤ k) (hd : 0 < d)
    (hw : avg G.u G.bare ≤ 1/((k:ℝ)-1))
    (mom : ∀ a, 9999/10000 < moment G.law a) :
    updateRead hk d (highTest k) G.law ≤
      highPoissonFactor k d (highR k) * (∫ t, highTest k t ∂G.law.toMeasure) := by
  let U (z : G.D × G.X) := (1-(G.base z.1).val)/(k:ℝ)
  have kn : (256:ℝ) ≤ k := by exact_mod_cast hk'
  have kp : (0:ℝ) < k := by linarith
  have hu (z) : U z ≤ 1/k :=
    div_le_div_of_nonneg_right (sub_le_self _ (G.base z.1).property.1) kp.le
  have hm (a) : avg G.joint (fun z => (G.post z.2).p a) = avg G.joint U := by
    rw [G.avg_pair,G.avg_pair]
    simp only [U,avg_const]
    exact sum_congr rfl fun j _ => congrArg (G.u.w j * ·) (G.cal j a)
  have hw' : avg G.joint (fun z => 1-(k:ℝ)*U z) ≤ 1/((k:ℝ)-1) := by
    rw [G.avg_pair]
    simp only [U,avg_const,mul_div_cancel₀ _ kp.ne',sub_sub_cancel]
    exact hw
  have hi (a) : 9999/10000 ≤ (k:ℝ)*avg G.joint (fun z => ((G.post z.2).p a)^2) :=
    (mom a).le.trans_eq (G.mom a)
  have hr0 : 0 ≤ highR k := by
    unfold highR
    exact sub_nonneg.mpr ((div_le_iff₀ kp).mpr (by linarith))
  rw [G.read]
  unfold updateRead
  simp_rw [G.high_degree hk]
  exact poisson_high_contraction hk d hd.le G.joint (G.post ∘ Prod.snd) (G.pre hk ∘ Prod.fst)
    U (fun _ _ => rfl) hu hr0 (actual_high_exterior hk' _ _ U hu hm hw' hi)

theorem high_pure {P : ER.Law} {μ : ProbabilityMeasure (T k)}
    (hd : 0 < d) (hL : 10000 ≤ Real.log k)
    (lo : 1.9999*(k:ℝ)*Real.log k ≤ d) (hi : d ≤ 2.0001*(k:ℝ)*Real.log k)
    (hw : wild P ≤ 1/((k:ℝ)-1)) (h : Balanced P μ) (hp : Push hk d μ μ) (high : High μ) :
    ∀ᵐ t ∂μ.toMeasure, ∃ b, (col k).letter t = revealedLetter b := by
  have good (a : Fin k) : moment μ a ∈ Set.Ioi (9999/10000:ℝ) := by
    have hsmall : (9999:ℝ)/10000 < 1 - 0.000001 := by norm_num
    exact lt_of_lt_of_le hsmall (high a)
  have hk' : 256 ≤ k := by exact_mod_cast (show (256:ℝ) ≤ k by linarith [huge_k_real hk hL])
  have hl : 0 ≤ (k:ℝ) * Real.log k := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hc := highPoissonFactor_lt_one hk' (by linarith) hd.le (by linarith) (by linarith)
  filter_upwards [contraction hk hd hw h hp isOpen_Ioi good (highTest k) high_nn hc
    (fun G gw => G.high_step hk hk' hd gw)] with t ht
  apply hard_bits_are_one_letter
  intro a
  let p := (col k).letter t
  have ha : highMark p a = 0 := le_antisymm
    ((single_le_sum (f:=highMark p) (fun b _ => Real.sqrt_nonneg _) (mem_univ a)).trans ht.le)
    (Real.sqrt_nonneg _)
  have he := Real.sq_sqrt (mul_nonneg (p.nn a) (sub_nonneg.mpr (p.le a)))
  change Real.sqrt (p.p a*(1-p.p a)) = 0 at ha
  rw [ha,zero_pow (by decide : (2:ℕ) ≠ 0)] at he
  rcases mul_eq_zero.mp he.symm with h0 | h1
  · exact Or.inl h0
  exact Or.inr (sub_eq_zero.mp h1).symm

#print axioms high_pure
end Response.ERLower.Chart
