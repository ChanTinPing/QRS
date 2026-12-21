module

public import Response.SATSign.FaceStep
@[expose] public section

namespace Response.SATSign
open Finset Set
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def intRowLower (J : ι → ι → ℤ) (l u : ι → ℤ) (i : ι) : ℤ :=
  ∑ j,min (J i j*l j) (J i j*u j)

def intRowUpper (J : ι → ι → ℤ) (l u : ι → ℤ) (i : ι) : ℤ :=
  ∑ j,max (J i j*l j) (J i j*u j)

def intReply (J : ι → ι → ℤ) (x : ι → ℤ) (i : ι) : ℤ :=
  ∑ j,J i j*x j

omit [DecidableEq ι] in
theorem intRowMidRadius (J : ι → ι → ℤ) (l u : ι → ℤ) (i : ι)
    (h : ∀ j,l j≤u j) :
    intRowLower J l u i =
        (intReply J (l+u) i-intReply (fun i j=>|J i j|) (u-l) i)/2 ∧
    intRowUpper J l u i =
        (intReply J (l+u) i+intReply (fun i j=>|J i j|) (u-l) i)/2 := by
  have hl : intReply J (l+u) i-intReply (fun i j=>|J i j|) (u-l) i =
      2*intRowLower J l u i := by
    unfold intReply intRowLower
    rw [← sum_sub_distrib,mul_sum]
    apply sum_congr rfl
    intro j _
    simp only [Pi.add_apply,Pi.sub_apply]
    by_cases H : 0≤J i j
    · rw [abs_of_nonneg H,min_eq_left (mul_le_mul_of_nonneg_left (h j) H)]; ring
    · have H' := lt_of_not_ge H
      rw [abs_of_neg H',min_eq_right (mul_le_mul_of_nonpos_left (h j) H'.le)]; ring
  have hu : intReply J (l+u) i+intReply (fun i j=>|J i j|) (u-l) i =
      2*intRowUpper J l u i := by
    unfold intReply intRowUpper
    rw [← sum_add_distrib,mul_sum]
    apply sum_congr rfl
    intro j _
    simp only [Pi.add_apply,Pi.sub_apply]
    by_cases H : 0≤J i j
    · rw [abs_of_nonneg H,max_eq_right (mul_le_mul_of_nonneg_left (h j) H)]; ring
    · have H' := lt_of_not_ge H
      rw [abs_of_neg H',max_eq_left (mul_le_mul_of_nonpos_left (h j) H'.le)]; ring
  rw [hl,hu]
  omega

noncomputable def boxToReal (X : ℤ) (w : ι → ℤ) (i : ι) : ℝ := (w i:ℝ)/X

noncomputable def realFaceMatrix (E Z a : ℤ) (J : ι → ι → ℤ) (i j : ι) : ℝ :=
  ((a:ℝ)/E)*((J i j:ℝ)/Z)

omit [DecidableEq ι] in
theorem intRow_toReal (J : ι → ι → ℤ) (l u : ι → ℤ) (i : ι)
    {E X Z a : ℤ} (hE : 0<E) (hX : 0<X) (hZ : 0<Z) (ha : 0≤a) :
    rowLower (realFaceMatrix E Z a J) (boxToReal X l) (boxToReal X u) i =
          ((a:ℝ)/((E:ℝ)*Z*X))*(intRowLower J l u i:ℝ) ∧
    rowUpper (realFaceMatrix E Z a J) (boxToReal X l) (boxToReal X u) i =
          ((a:ℝ)/((E:ℝ)*Z*X))*(intRowUpper J l u i:ℝ) := by
  let c : ℝ := ((a:ℝ)/((E:ℝ)*Z*X))
  have hc : 0≤c := by unfold c; positivity
  have hprod (w : ι → ℤ) (j : ι) :
      realFaceMatrix E Z a J i j*boxToReal X w j=c*((J i j*w j:ℤ):ℝ) := by
    unfold realFaceMatrix boxToReal c
    push_cast
    have hE' : (E:ℝ)≠0 := by positivity
    have hX' : (X:ℝ)≠0 := by positivity
    have hZ' : (Z:ℝ)≠0 := by positivity
    field_simp
  constructor
  · unfold rowLower intRowLower
    rw [Int.cast_sum,mul_sum]
    apply sum_congr rfl
    intro j _
    simp only [hprod,Int.cast_min]
    exact (Monotone.map_min (fun x y h=>mul_le_mul_of_nonneg_left h hc)).symm
  · unfold rowUpper intRowUpper
    rw [Int.cast_sum,mul_sum]
    apply sum_congr rfl
    intro j _
    simp only [hprod,Int.cast_max]
    exact (Monotone.map_max (fun x y h=>mul_le_mul_of_nonneg_left h hc)).symm

theorem int_reply_rate {E X Z a w v q : ℤ} (h : q*E=Z*X) (hE : 0<E) (hq : 0<q) :
    realReply E (2*a*w) v q = (w:ℝ)* (2*((a:ℝ)/(E*Z*X))*(v:ℝ)) := by
  have hh : (q:ℝ)*(E:ℝ)=(Z:ℝ)*(X:ℝ) := by exact_mod_cast h
  unfold realReply
  push_cast
  rw [show (E:ℝ)*(Z:ℝ)*(X:ℝ)=(E:ℝ)*((Z:ℝ)*(X:ℝ)) by ring,← hh]
  have hE' : (E:ℝ)≠0 := by positivity
  have hq' : (q:ℝ)≠0 := by positivity
  field_simp

def gridLower (E Q a b q : ℤ) (n W l cap : ι → ℤ) (active : ι → Bool)
    (J : ι → ι → ℤ) (u : ι → ℤ) (i : ι) : ℤ :=
  if active i then
    faceShrinkLo E b (n i) (2*a*W i) (intRowLower J l u i) q Q (l i) (cap i)
  else l i

def gridUpper (E Q a b q : ℤ) (n W u : ι → ℤ) (active : ι → Bool)
    (J : ι → ι → ℤ) (l : ι → ℤ) (i : ι) : ℤ :=
  if active i then
    faceShrinkHi E b (n i) (2*a*W i) (intRowUpper J l u i) q Q (u i)
  else u i

/-- This is the certificate's exact real semantics for one simultaneous
integer box update. No assumption that coordinates update in order is needed. -/
theorem gridFaceStep (J : ι → ι → ℤ) (hJ : ∀ i j,J i j=J j i)
    (active : ι → Bool) (n W l u cap : ι → ℤ)
    {E X Z Q a b q : ℤ}
    (hE : 0<E) (hX : 0<X) (hZ : 0<Z) (hQ : 0<Q)
    (ha : 0≤a) (hb : 0≤b) (hb' : 2*b<E) (hq : 0<q)
    (hscale : X*Q=E^2) (hqscale : q*E=Z*X)
    (hn : ∀ i,0<n i) (hW : ∀ i,0<W i) (hl : ∀ i,0≤l i) (hU : ∀ i,0≤u i)
    (horder : ∀ i,gridLower E Q a b q n W l cap active J u i ≤
                   gridUpper E Q a b q n W u active J l i)
    {x : ι → ℝ} (hx : x∈realBox (boxToReal X l) (boxToReal X u))
    (hm : IsMaxOn (faceScore (realFaceMatrix E Z a J)
      (weightedLoss ((b:ℝ)/E) (boxToReal E n) (fun i=>(W i:ℝ)))) (realBox (boxToReal X l) (boxToReal X u)) x) :
    let l' := boxToReal X (gridLower E Q a b q n W l cap active J u)
    let u' := boxToReal X (gridUpper E Q a b q n W u active J l)
    x∈realBox l' u' ∧ IsMaxOn (faceScore (realFaceMatrix E Z a J)
      (weightedLoss ((b:ℝ)/E) (boxToReal E n) (fun i=>(W i:ℝ)))) (realBox l' u') x := by
  have hX' : 0<(X:ℝ) := by positivity
  have hE' : 0<(E:ℝ) := by positivity
  have hbR : (b:ℝ)/E<1/2 := (div_lt_iff₀ hE').2 (by
    have h' : 2*(b:ℝ)<(E:ℝ) := by exact_mod_cast hb'
    linarith)
  have hh (i : ι) : 0≤2*a*W i := by have := hW i; positivity
  have low (i : ι) :=
    faceShrinkLo_sound (n:=n i) (p:=2*a*W i) (v:=intRowLower J l u i)
      (old:=l i) (cap:=cap i) hE hX hQ hscale hb hb' (hn i) (hh i) hq (hl i)
  have up (i : ι) :=
    faceShrinkHi_sound (n:=n i) (p:=2*a*W i) (v:=intRowUpper J l u i)
      (old:=u i) hE hX hQ hscale hb hb' (hn i) (hh i) hq (hU i)
  apply lossBox_tighten _ (fun i j=>by simp [realFaceMatrix,hJ i j])
    _ _ _ (by positivity) hbR (fun i=>by unfold boxToReal; have := hn i; positivity)
    (fun i=>by exact_mod_cast hW i) (fun i=>by unfold boxToReal; have := hl i; positivity) hx hm
  · intro i
    apply div_le_div_of_nonneg_right _ hX'.le
    unfold gridLower
    split_ifs
    · exact_mod_cast (low i).1
    · exact le_rfl
  · intro i
    apply div_le_div_of_nonneg_right _ hX'.le
    unfold gridUpper
    split_ifs
    · exact_mod_cast (up i).1
    · exact le_rfl
  · exact fun i=>div_le_div_of_nonneg_right (by exact_mod_cast horder i) hX'.le
  · intro i
    unfold boxToReal gridLower
    split_ifs
    · rcases (low i).2 with h|h
      · exact Or.inl (congrArg (fun z : ℤ=>(z:ℝ)/X) h)
      · refine Or.inr ((div_le_iff₀ (by exact_mod_cast hW i : (0:ℝ)<(W i:ℝ))).2 ?_)
        have hrow := (intRow_toReal J l u i hE hX hZ ha).1
        unfold boxToReal at hrow
        rw [hrow]
        rw [int_reply_rate hqscale hE hq] at h
        simpa only [mul_comm,mul_left_comm,mul_assoc] using h
    · exact Or.inl rfl
  · intro i
    unfold boxToReal gridUpper
    split_ifs
    · rcases (up i).2 with h|h
      · exact Or.inl (congrArg (fun z : ℤ=>(z:ℝ)/X) h)
      · refine Or.inr ((le_div_iff₀ (by exact_mod_cast hW i : (0:ℝ)<(W i:ℝ))).2 ?_)
        have hrow := (intRow_toReal J l u i hE hX hZ ha).2
        unfold boxToReal at hrow
        rw [hrow]
        rw [int_reply_rate hqscale hE hq] at h
        simpa only [mul_comm,mul_left_comm,mul_assoc] using h
    · exact Or.inl rfl

def integerFaceIterate (J : ι → ι → ℤ) (active : ι → Bool) (n W cap : ι → ℤ)
    (E Q a b q : ℤ) : ℕ → ((ι → ℤ) × (ι → ℤ)) → ((ι → ℤ) × (ι → ℤ))
  | 0, B => B
  | k+1, B =>
      let l := gridLower E Q a b q n W B.1 cap active J B.2
      let u := gridUpper E Q a b q n W B.2 active J B.1
      integerFaceIterate J active n W cap E Q a b q k (l,u)

omit [DecidableEq ι] in
theorem gridLower_least (E Q a b q : ℤ) (n W l cap : ι → ℤ)
    (active : ι → Bool) (J : ι → ι → ℤ) (u : ι → ℤ) (i : ι) :
    l i≤gridLower E Q a b q n W l cap active J u i := by
  unfold gridLower faceShrinkLo
  split_ifs
  · exact le_max_left _ _
  · exact le_rfl
  · exact le_rfl

/-- For each round the verifier checks only that the new box has not
emptied. All other real stationarity and monotonicity is supplied by the
proved semantics above. -/
def FaceGridFeasible (J : ι → ι → ℤ) (active : ι → Bool) (n W cap : ι → ℤ)
    (E Q a b q : ℤ) : ℕ → ((ι → ℤ) × (ι → ℤ)) → Prop
  | 0, _ => True
  | k+1, B =>
      let l := gridLower E Q a b q n W B.1 cap active J B.2
      let u := gridUpper E Q a b q n W B.2 active J B.1
      (∀ i,l i≤u i) ∧ FaceGridFeasible J active n W cap E Q a b q k (l,u)

theorem gridFaceIterate (J : ι → ι → ℤ) (hJ : ∀ i j,J i j=J j i)
    (active : ι → Bool) (n W cap : ι → ℤ) {E X Z Q a b q : ℤ}
    (hE : 0<E) (hX : 0<X) (hZ : 0<Z) (hQ : 0<Q)
    (ha : 0≤a) (hb : 0≤b) (hb' : 2*b<E) (hq : 0<q)
    (hscale : X*Q=E^2) (hqscale : q*E=Z*X)
    (hn : ∀ i,0<n i) (hW : ∀ i,0<W i) {x : ι → ℝ}
    (k : ℕ) (B : (ι → ℤ) × (ι → ℤ)) (hl : ∀ i,0≤B.1 i) (hU : ∀ i,0≤B.2 i)
    (hF : FaceGridFeasible J active n W cap E Q a b q k B)
    (hx : x∈realBox (boxToReal X B.1) (boxToReal X B.2))
    (hm : IsMaxOn (faceScore (realFaceMatrix E Z a J)
      (weightedLoss ((b:ℝ)/E) (boxToReal E n) (fun i=>(W i:ℝ)))) (realBox (boxToReal X B.1) (boxToReal X B.2)) x) :
    let out := integerFaceIterate J active n W cap E Q a b q k B
    let S := realBox (boxToReal X out.1) (boxToReal X out.2)
    x∈S ∧ IsMaxOn (faceScore (realFaceMatrix E Z a J)
      (weightedLoss ((b:ℝ)/E) (boxToReal E n) (fun i=>(W i:ℝ)))) S x := by
  induction k generalizing B with
  | zero => exact ⟨hx,hm⟩
  | succ k ih =>
    let l := gridLower E Q a b q n W B.1 cap active J B.2
    let u := gridUpper E Q a b q n W B.2 active J B.1
    have hF' : (∀ i,l i≤u i) ∧ FaceGridFeasible J active n W cap E Q a b q k (l,u) := hF
    have hl' (i : ι) : 0≤l i := (hl i).trans (gridLower_least E Q a b q n W B.1 cap active J B.2 i)
    have hu' (i : ι) : 0≤u i := (hl' i).trans (hF'.1 i)
    have H := gridFaceStep J hJ active n W B.1 B.2 cap hE hX hZ hQ ha hb hb' hq hscale hqscale hn hW hl hU hF'.1 hx hm
    exact ih (l,u) hl' hu' hF'.2 H.1 H.2

end Response.SATSign

