module

public import SATEnergyColourReveal
@[expose] public section

/-!
# Physical size bias of coloured socket words

For a fixed realization of the word table (possibly with highly dependent
rows), the uniform unblocked colour partner sees a (word, position) with
multiplicity exactly the number of vertices carrying that word. There is
no assumption of a uniform draw over types. This matches the typed
offspring kernel before depletion and rare-neighbourhood charges.
-/
noncomputable section
open scoped Classical BigOperators
namespace Response.SATModel.EnergyBridge
open Response.ER Response.SATGraph Finset

variable {X Y : Type} [Fintype X] [Fintype Y]

theorem uniform_push_weight [Nonempty X] (f : X → Y) (y : Y) [Fintype {x : X // f x = y}] :
    (Response.SATGraph.push (Probe.uniform X) f).w y =
      (Fintype.card {x : X // f x = y} : ℝ) / Fintype.card X := by
  simp only [Response.SATGraph.push,Response.SATGraph.mix,Response.SATGraph.atom,
    Probe.avg,Probe.uniform,mul_ite,mul_one,mul_zero,← Finset.sum_filter]
  rw [Fintype.card_subtype,Finset.sum_const,nsmul_eq_mul]
  exact (div_eq_mul_inv _ _).symm

variable {V P W A : Type}

abbrev ColourSockets (word : V → W) (colour : W → P → A) (s : A) :=
  {x : V × P // colour (word x.1) x.2 = s}

abbrev ColourWord (colour : W → P → A) (s : A) :=
  {z : W × P // colour z.1 z.2 = s}

def readSocketWord (word : V → W) (colour : W → P → A) (s : A) :
    ColourSockets word colour s → ColourWord colour s :=
  fun x => ⟨(word x.val.1,x.val.2),x.property⟩

def socketWordFiber (word : V → W) (colour : W → P → A) (s : A)
    (z : ColourWord colour s) :
    {x : ColourSockets word colour s // readSocketWord word colour s x = z} ≃
      {v : V // word v = z.val.1} where
  toFun x := ⟨x.val.val.1,congrArg (fun y : ColourWord colour s => y.val.1) x.property⟩
  invFun v := ⟨⟨(v.val,z.val.2),by simpa only [v.property] using z.property⟩,Subtype.ext (Prod.ext v.property rfl)⟩
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact (congrArg (fun y : ColourWord colour s => y.val.2) x.property).symm
  right_inv _ := rfl

variable [Fintype V] [Fintype P] [Fintype W]

theorem socketWord_uniform_weight (word : V → W) (colour : W → P → A) (s : A)
    [Nonempty (ColourSockets word colour s)] (z : ColourWord colour s) :
    (Response.SATGraph.push (Probe.uniform (ColourSockets word colour s))
      (readSocketWord word colour s)).w z =
      (Fintype.card {v : V // word v = z.val.1} : ℝ) / Fintype.card (ColourSockets word colour s) := by
  rw [uniform_push_weight]
  congr 1
  exact_mod_cast Fintype.card_congr (socketWordFiber word colour s z)

/-- No independence of the previously revealed rows is needed: conditional
on the completed colour fibre the unqueried partner is exactly size biased
by physical vertex multiplicity. -/
theorem physical_injection_socketWord {I : Type} [Fintype I] (word : V → W)
    (colour : W → P → A) (s : A) [Nonempty (ColourSockets word colour s)]
    [Nonempty (I ↪ ColourSockets word colour s)] (i : I) (z : ColourWord colour s) :
    Probe.avg (Probe.uniform (I ↪ ColourSockets word colour s)) (fun e =>
      if readSocketWord word colour s (e i) = z then 1 else 0) =
      (Fintype.card {v : V // word v = z.val.1} : ℝ) / Fintype.card (ColourSockets word colour s) := by
  calc
    _ = Probe.avg (Probe.uniform (ColourSockets word colour s)) (fun x =>
      if readSocketWord word colour s x = z then 1 else 0) :=
        uniform_embed_partner i (fun x => if readSocketWord word colour s x = z then 1 else 0)
    _ = _ := by
      rw [← Response.SATGraph.avg_push (Probe.uniform (ColourSockets word colour s))
        (readSocketWord word colour s) (fun w => if w = z then 1 else 0)]
      simp only [Probe.avg,mul_ite,mul_one,mul_zero, Finset.sum_ite_eq',Finset.mem_univ,ite_true]
      exact socketWord_uniform_weight word colour s z

theorem normalize_counts_l1 {E : Type} [Fintype E] (a b : E → ℝ)
    (hb : ∀ i, 0 ≤ b i)
    (hA : 0 < ∑ i, a i) (hB : 0 < ∑ i, b i) :
    (∑ i, |a i / (∑ j, a j) - b i / (∑ j, b j)|) ≤
      2 * (∑ i, |a i - b i|) / (∑ j, a j) := by
  let A := ∑ i, a i
  let B := ∑ i, b i
  have hAB : |B-A| ≤ ∑ i, |a i-b i| := by
    rw [abs_sub_comm]
    change |(∑ i, a i) - ∑ i, b i| ≤ _
    rw [← Finset.sum_sub_distrib]
    exact Finset.abs_sum_le_sum_abs _ _
  have hZ (i : E) : a i/A - b i/B = (a i-b i)/A + (b i/B)*(B-A)/A := by
    have hA' : A ≠ 0 := hA.ne'
    have hB' : B ≠ 0 := hB.ne'
    field_simp
    ring
  have hs : (∑ i, |a i/A - b i/B|) ≤
      (∑ i, |a i-b i|)/A + |B-A|/A := by
    simp_rw [hZ]
    calc
      _ ≤ ∑ i, (|(a i-b i)/A| + |(b i/B)*(B-A)/A|) :=
        Finset.sum_le_sum fun i _ => abs_add_le _ _
      _ = _ := by
        have hA' : |A| = A := abs_of_pos hA
        have hB' : |B| = B := abs_of_pos hB
        have hh (i : E) : |b i| = b i := abs_of_nonneg (hb i)
        simp only [abs_div,abs_mul,hA',hB',hh]
        rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div,
          ← Finset.sum_mul, ← Finset.sum_div]
        change _ / A + B / B * |B-A| / A = _
        rw [div_self hB.ne',one_mul]
  calc
    _ ≤ (∑ i, |a i-b i|)/A + |B-A|/A := hs
    _ ≤ _ := by
      rw [← add_div,two_mul]
      exact div_le_div_of_nonneg_right (add_le_add_right hAB _) hA.le

#print axioms uniform_push_weight
#print axioms socketWord_uniform_weight
#print axioms physical_injection_socketWord
#print axioms normalize_counts_l1
end Response.SATModel.EnergyBridge
