module

public import Response.SATSign.FaceScoreTotal
@[expose] public section

namespace Response.SATSign
open Set
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- End-to-end real maximization certificate once the signed integer matrix,
initial box and finite integer inequality are supplied. It includes no
external analytic assumption on how those inputs were constructed. -/
theorem gridFaceCertificate (J : ι → ι → ℤ) (hJ : ∀ i j,J i j=J j i)
    (active : ι → Bool) (n W l u cap : ι → ℤ)
    {E X P Z Q₁ Q₂ η b q : ℤ}
    (hE : 0<E) (hX : 0<X) (hP : P=2*X) (hZ : 0<Z) (hQ₁ : 0<Q₁) (hQ₂ : 0<Q₂)
    (hη : 0≤η) (hb : 0≤b) (hb' : 2*b<E) (hq : 0<q)
    (hscale₁ : X*Q₁=E^2) (hscale₂ : P*Q₂=E^2) (hqscale : q*E=Z*X)
    (hn : ∀ i,0<n i) (hW : ∀ i,0<W i) (hl : ∀ i,0≤l i) (hlu : ∀ i,l i≤u i)
    (h₂ : (E^2/2)*2=E^2)
    (hA : (E^4/(E*Z*P))*(E*Z*P)=E^4) (hB : (E^4/(E*Z*P^2))*(E*Z*P^2)=E^4)
    (steps : ℕ) (hF : FaceGridFeasible J active n W cap E Q₁ η b q steps (l,u))
    {value : ℝ}
    (hval : let out := integerFaceIterate J active n W cap E Q₁ η b q steps (l,u)
       (gridTotal J n W out.1 out.2 E Z P Q₂ b η:ℝ) ≤ (E:ℝ)^4*value) :
    ∀ x∈realBox (boxToReal X l) (boxToReal X u),
      faceScore (realFaceMatrix E Z η J)
        (weightedLoss ((b:ℝ)/E) (boxToReal E n) (fun i=>(W i:ℝ))) x≤value := by
  let A := realFaceMatrix E Z η J
  let L := weightedLoss ((b:ℝ)/E) (boxToReal E n) (fun i=>(W i:ℝ))
  have hP' : 0<P := by omega
  have hX' : 0<(X:ℝ) := by positivity
  have hU (i : ι) : 0≤u i := (hl i).trans (hlu i)
  have hne : (realBox (boxToReal X l) (boxToReal X u)).Nonempty := by
    refine ⟨boxToReal X l,mem_realBox.mpr ?_⟩
    exact fun i=>⟨le_rfl,div_le_div_of_nonneg_right (by exact_mod_cast hlu i) hX'.le⟩
  have hcont : ContinuousOn (faceScore A L) (realBox (boxToReal X l) (boxToReal X u)) := by
    apply Continuous.continuousOn
    unfold faceScore bilinearRows L weightedLoss loss
    fun_prop
  obtain ⟨x,hx,hm⟩ := (realBox_isCompact (boxToReal X l) (boxToReal X u)).exists_isMaxOn hne hcont
  let out := integerFaceIterate J active n W cap E Q₁ η b q steps (l,u)
  have ho := gridFaceIterate J hJ active n W cap hE hX hZ hQ₁ hη hb hb' hq hscale₁ hqscale hn hW
    steps (l,u) hl hU hF hx hm
  have hlout : ∀ i,0≤out.1 i := by
    have helper {B : (ι → ℤ) × (ι → ℤ)} {k : ℕ} (hs : ∀ i,0≤B.1 i) :
        ∀ i,0≤(integerFaceIterate J active n W cap E Q₁ η b q k B).1 i := by
      induction k generalizing B with
      | zero => exact hs
      | succ k ih =>
        intro i
        apply ih ?_ i
        intro j
        exact (hs j).trans (gridLower_least E Q₁ η b q n W B.1 cap active J B.2 j)
    exact helper hl
  have hluout (i : ι) : out.1 i≤out.2 i := by
    obtain ⟨hh₁,hh₂⟩ := mem_realBox.mp ho.1 i
    have hh : (out.1 i:ℝ)/X≤(out.2 i:ℝ)/X := hh₁.trans hh₂
    exact_mod_cast (div_le_div_iff_of_pos_right hX').mp hh
  have hScore := gridTotal_sound J hJ n W out.1 out.2 hE hZ hX hP hQ₂ hscale₂ hb hb' hη hn hW
    hlout hluout ho.1 h₂ hA hB
  have H : faceScore A L x≤value :=
    le_of_mul_le_mul_left ((show (E:ℝ)^4*faceScore A L x≤_ from hScore).trans hval)
      (by positivity)
  intro y hy
  exact (hm hy).trans H

end Response.SATSign
