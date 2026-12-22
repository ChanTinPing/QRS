module

public import BookPrivateCavitySameMStaticTrueDegreeGateParameterIntegral
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Set
noncomputable section

structure DegreeGateParameterJet where
  v : ℝ→ℝ
  d : ℝ→ℝ
  dd : ℝ→ℝ
  ddd : ℝ→ℝ

def DegreeGateParameterJet.WellFormed (J : DegreeGateParameterJet) (U : Set ℝ) : Prop :=
  ∀ a∈U,HasDerivAt J.v (J.d a) a ∧ HasDerivAt J.d (J.dd a) a ∧ HasDerivAt J.dd (J.ddd a) a

def DegreeGateParameterJet.const (c : ℝ) : DegreeGateParameterJet :=
  ⟨fun _=>c,fun _=>0,fun _=>0,fun _=>0⟩

def DegreeGateParameterJet.affine (c m : ℝ) : DegreeGateParameterJet :=
  ⟨fun x=>c+m*x,fun _=>m,fun _=>0,fun _=>0⟩

def DegreeGateParameterJet.mul (F G : DegreeGateParameterJet) : DegreeGateParameterJet :=
  ⟨fun a=>F.v a*G.v a,fun a=>F.d a*G.v a+F.v a*G.d a,
   fun a=>F.dd a*G.v a+2*F.d a*G.d a+F.v a*G.dd a,
   fun a=>F.ddd a*G.v a+3*F.dd a*G.d a+3*F.d a*G.dd a+F.v a*G.ddd a⟩

def DegreeGateParameterJet.oneSub (F : DegreeGateParameterJet) : DegreeGateParameterJet :=
  ⟨fun a=>1-F.v a,fun a=> -F.d a,fun a=> -F.dd a,fun a=> -F.ddd a⟩

theorem DegreeGateParameterJet.const_wellFormed (c : ℝ) (U : Set ℝ) :
    (const c).WellFormed U := fun a _=>⟨hasDerivAt_const a c,hasDerivAt_const a 0,hasDerivAt_const a 0⟩

theorem DegreeGateParameterJet.affine_wellFormed (c m : ℝ) (U : Set ℝ) :
    (affine c m).WellFormed U := by
  intro a _
  refine ⟨?_,hasDerivAt_const a m,hasDerivAt_const a 0⟩
  simpa [affine] using (((hasDerivAt_id a).const_mul m).const_add c)

theorem DegreeGateParameterJet.mul_wellFormed (F G : DegreeGateParameterJet) (U : Set ℝ)
    (hF : F.WellFormed U) (hG : G.WellFormed U) : (F.mul G).WellFormed U := by
  intro a ha
  obtain ⟨hF₀,hF₁,hF₂⟩ := hF a ha
  obtain ⟨hG₀,hG₁,hG₂⟩ := hG a ha
  refine ⟨?_,?_,?_⟩
  · exact hF₀.mul hG₀
  · convert (hF₁.mul hG₀).add (hF₀.mul hG₁) using 1
    · rfl
    · dsimp only [mul]
      ring
  · convert ((hF₂.mul hG₀).add (((hF₁.const_mul 2).mul hG₁))).add (hF₀.mul hG₂)
      using 1
    · funext x
      change F.dd x * G.v x + 2 * F.d x * G.d x + F.v x * G.dd x =
        F.dd x * G.v x + (2 * F.d x) * G.d x + F.v x * G.dd x
      rfl
    · dsimp only [mul]
      ring

theorem DegreeGateParameterJet.oneSub_wellFormed (F : DegreeGateParameterJet) (U : Set ℝ)
    (hF : F.WellFormed U) : F.oneSub.WellFormed U := by
  intro a ha
  obtain ⟨hF₀,hF₁,hF₂⟩ := hF a ha
  exact ⟨hF₀.const_sub 1,hF₁.neg,hF₂.neg⟩

def DegreeGateParameterJet.integral (F : ℝ→DegreeGateParameterJet) (b : ℝ) :
    DegreeGateParameterJet :=
  ⟨fun a=>∫ t in (0:ℝ)..b,(F t).v a,fun a=>∫ t in (0:ℝ)..b,(F t).d a,
    fun a=>∫ t in (0:ℝ)..b,(F t).dd a,fun a=>∫ t in (0:ℝ)..b,(F t).ddd a⟩


theorem DegreeGateParameterJet.integral_wellFormed (F : ℝ→DegreeGateParameterJet)
    (b C₁ C₂ C₃ : ℝ) (hb : 0≤b) (U : Set ℝ) (hU : IsOpen U)
    (hF : ∀ t∈Ioc 0 b,(F t).WellFormed U)
    (hC : ∀ a∈U,ContinuousOn (fun t=>(F t).v a) (Icc 0 b) ∧
      ContinuousOn (fun t=>(F t).d a) (Icc 0 b) ∧
      ContinuousOn (fun t=>(F t).dd a) (Icc 0 b) ∧
      ContinuousOn (fun t=>(F t).ddd a) (Icc 0 b))
    (hB : ∀ t∈Ioc 0 b,∀ a∈U,‖(F t).d a‖≤C₁ ∧ ‖(F t).dd a‖≤C₂ ∧ ‖(F t).ddd a‖≤C₃) :
    (integral F b).WellFormed U := by
  intro a ha
  obtain ⟨r,hr,hrU⟩ := Metric.isOpen_iff.mp hU a ha
  obtain ⟨_,hC₁,hC₂,hC₃⟩ := hC a ha
  refine ⟨?_,?_,?_⟩
  · exact degree_gate_parameter_deriv_under_integral (fun a t=>(F t).v a)
      (fun a t=>(F t).d a) a b r C₁ hb hr (fun x hx=>(hC x (hrU hx)).1) hC₁
      (fun t ht x hx=>(hB t ht x (hrU hx)).1) (fun t ht x hx=>(hF t ht x (hrU hx)).1)
  · exact degree_gate_parameter_deriv_under_integral (fun a t=>(F t).d a)
      (fun a t=>(F t).dd a) a b r C₂ hb hr (fun x hx=>(hC x (hrU hx)).2.1) hC₂
      (fun t ht x hx=>(hB t ht x (hrU hx)).2.1) (fun t ht x hx=>(hF t ht x (hrU hx)).2.1)
  · exact degree_gate_parameter_deriv_under_integral (fun a t=>(F t).dd a)
      (fun a t=>(F t).ddd a) a b r C₃ hb hr (fun x hx=>(hC x (hrU hx)).2.2.1) hC₃
      (fun t ht x hx=>(hB t ht x (hrU hx)).2.2) (fun t ht x hx=>(hF t ht x (hrU hx)).2.2)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
