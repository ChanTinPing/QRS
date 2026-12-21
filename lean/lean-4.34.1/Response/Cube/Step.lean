module

public import Response.Cube.Guards
@[expose] public section

noncomputable section
open Set MeasureTheory
namespace Response.Cube.Ideal

abbrev pair (X Y : Space) : Space where
  Ω := X.Ω × Y.Ω
  ms := inferInstance
  μ := X.μ.prod Y.μ
  prob := inferInstance

theorem rect (X Y : Space) (A : Set X.Ω) (B : Set Y.Ω) :
    (pair X Y).μ.real (A ×ˢ B) = X.μ.real A * Y.μ.real B := by
  simp only [pair,Measure.real,Measure.prod_prod,ENNReal.toReal_mul]

abbrev row (T : Tree) (m : ℕ) := iid m (iid 3 T.X)

abbrev branches (T : Tree) (d m : ℕ) := pair (row (layer T (d-2)) m)
  (pair (timed (row T (d-2))) (timed (row T (d-2))))

/-- If a sibling supplies the maximum, the extra clock is the time of
the continuing child, lying strictly above the next event. Otherwise
both off-path clocks belong to siblings. -/
def other (T : Tree) (d : ℕ) (sib : Bool) (s t : ℝ) :
    Set (timed (row T (d-2))).Ω :=
  if sib then Ioc s t ×ˢ pass T.X (d-2) (T.atTime s) else guard T (d-2) s t

def checkStep (T : Tree) (d m : ℕ) (sib : Bool) (s t : ℝ) :
    Set (branches T d m).Ω :=
  pass (layer T (d-2)).X m ((layer T (d-2)).atTime t) ×ˢ guard T (d-2) s t ×ˢ other T d sib s t

theorem pass_joint {α : Type} [MeasurableSpace α] (T : Tree) (m : ℕ)
    {f : α → ℝ} {x : α → (row T m).Ω} (hf : Measurable f) (hx : Measurable x) :
    MeasurableSet {p | x p ∈ pass T.X m (T.atTime (f p))} :=
  (safe_meas T m).preimage (hf.prodMk hx)

theorem guard_joint {α : Type} [MeasurableSpace α] (T : Tree) (m : ℕ)
    {s t : α → ℝ} {x : α → (timed (row T m)).Ω}
    (hs : Measurable s) (ht : Measurable t) (hx : Measurable x) :
    MeasurableSet {p | x p ∈ guard T m (s p) (t p)} :=
  (measurableSet_le hx.fst ht).inter (pass_joint T m (hs.min hx.fst) hx.snd)

theorem step_joint {α : Type} [MeasurableSpace α] (T : Tree) (d m : ℕ)
    (sib : Bool) {s t : α → ℝ} {x : α → (branches T d m).Ω}
    (hs : Measurable s) (ht : Measurable t) (hx : Measurable x) :
    MeasurableSet {p | x p ∈ checkStep T d m sib (s p) (t p)} := by
  change MeasurableSet
    ({p | (x p).1 ∈ pass (layer T (d-2)).X m ((layer T (d-2)).atTime (t p))} ∩
      ({p | (x p).2.1 ∈ guard T (d-2) (s p) (t p)} ∩
       {p | (x p).2.2 ∈ other T d sib (s p) (t p)}))
  apply (pass_joint (layer T (d-2)) m ht hx.fst).inter
  apply (guard_joint T (d-2) hs ht hx.snd.fst).inter
  cases sib
  · exact guard_joint T (d-2) hs ht hx.snd.snd
  · exact ((measurableSet_lt hs hx.snd.snd.fst).inter
      (measurableSet_le hx.snd.snd.fst ht)).inter (pass_joint T _ hs hx.snd.snd.snd)

theorem other_bound (d n : ℕ) (sib : Bool) {s t : ℝ} (lo : 0 ≤ s)
    (st : s ≤ t) (hi : t ≤ 1) (small : t^3 ≤ 1/2) :
    let T := subtree d n
    (timed (row T (d-2))).μ.real (other T d sib s t) ≤ J d s t := by
  intro T
  cases sib
  · exact (sibling_guard d n lo st hi small).le
  · have e : uniform.real (Ioc s t) = t-s := by
      have h : Ioc s t ⊆ Ioc (0:ℝ) 1 := Ioc_subset_Ioc lo hi
      rw [Measure.real,uniform,Measure.restrict_apply measurableSet_Ioc,
        inter_eq_self_of_subset_left h,Real.volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr st)]
    change (pair coin (row T (d-2))).μ.real (Ioc s t ×ˢ _) ≤ _
    rw [rect,survival T.X (d-2) (T.meas s)]
    change uniform.real _ * (1-(subtree d n).cdf s ^ 3)^(d-2) ≤ _
    rw [e,subtree_cdf _ _ lo (st.trans hi) ((pow_le_pow_left₀ lo st 3).trans small)]
    exact le_add_of_nonneg_left (cavity_range d lo).1

theorem step_bound (d n m : ℕ) (sib : Bool) (hm : d-2 ≤ m+1)
    {s t r : ℝ} (hr : 0 < r) (lo : 0 ≤ s) (st : s ≤ t) (hi : t ≤ 1)
    (small : t^3 ≤ 1/2) :
    let T := subtree d n
    (branches T d m).μ.real (checkStep T d m sib s t) ≤
      2*survivalAt d t*((r+t)/(r+s)*(r+cavityA d t))^2 := by
  intro T
  rw [checkStep,rect,rect,pow_two]
  obtain ⟨a,b⟩ := guard_envelope d hr lo st small
  have p := (survival_range d (lo.trans st) small).1
  refine mul_le_mul (parent_guard d (n+1) m hm (lo.trans st) hi small)
    (mul_le_mul ?_ ((other_bound d n sib lo st hi small).trans b)
      measureReal_nonneg (a.trans b)) (by positivity) (by positivity)
  exact (sibling_guard d n lo st hi small).le.trans b

end Response.Cube.Ideal
