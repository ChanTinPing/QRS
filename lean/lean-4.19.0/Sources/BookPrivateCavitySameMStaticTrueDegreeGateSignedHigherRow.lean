module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedAnyRow
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedHigherForcing
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Set Finset
open scoped Classical BigOperators
noncomputable section

theorem degree_gate_signed_second_row {T : Type*} (A : Finset T)
    (k b l r u v w x c : T→ℝ) (a h Z Y B D K P C : ℝ) (ha : 0≤a) (hh : 0<h)
    (hZ : 0≤Z) (hY : 0≤Y) (hB : 0≤B) (hP : 0≤P) 
    (hk : ∀ q∈A,0≤k q ∧ a*k q≤1)
    (hb : ∀ q∈A,|b q|≤B ∧ |b q-1|≤D)
    (hK : ∑ q∈A,k q≤K)
    (hl : ∀ q∈A,|l q|≤Z) (hr : ∀ q∈A,|r q|≤Z)
    (hu : ∀ q∈A,|u q|≤Y) (hv : ∀ q∈A,|v q|≤Y) (hw : ∀ q∈A,|w q|≤Y)
    (hx : ∀ q∈A,|x q|≤P) (hc : ∀ q∈A,|c q|≤C) :
    let raw := ∑ q∈A,(b q*((1-a*k q)*(l q+r q+u q+v q+w q+c q+(x q)^2)-2*k q*x q))
    let linear := ∑ q∈A,(l q+r q)
    |(linear-raw)/h|≤((2*Z)*((A.card:ℝ)*D+a*K)+(3*Y)*B*(A.card:ℝ)+B*((A.card:ℝ)*(C+P^2)+2*P*K))/h := by
  intro raw linear
  let err := fun q=>b q*((1-a*k q)*(c q+(x q)^2)-2*k q*x q)
  have hErr : ∑ q∈A,|err q|≤B*((A.card:ℝ)*(C+P^2)+2*P*K) :=
    degree_gate_signed_second_nonlinear_with_denom A b k x c a B P K C hB hP ha
      (fun q hq=>(hb q hq).1) hk hx hc hK
  have hf := degree_gate_signed_any_row A k b l r u v w err a h Z Y B D K _ ha hh
    hZ hY hB hk hb hK hl hr hu hv hw hErr
  have hEq : raw=(∑ q∈A,(b q*(1-a*k q)*(l q+r q+u q+v q+w q)+err q)) := by
    unfold raw
    exact Finset.sum_congr rfl (fun q _=>by dsimp [err]; ring)
  rw [hEq]
  exact hf

theorem degree_gate_signed_third_row {T : Type*} (A : Finset T)
    (k b l r u v w x y c : T→ℝ) (a h Z Y B D K P Q C : ℝ) (ha : 0≤a) (hh : 0<h)
    (hZ : 0≤Z) (hY : 0≤Y) (hB : 0≤B) (hP : 0≤P) (hQ : 0≤Q) 
    (hk : ∀ q∈A,0≤k q ∧ a*k q≤1)
    (hb : ∀ q∈A,|b q|≤B ∧ |b q-1|≤D)
    (hK : ∑ q∈A,k q≤K)
    (hl : ∀ q∈A,|l q|≤Z) (hr : ∀ q∈A,|r q|≤Z)
    (hu : ∀ q∈A,|u q|≤Y) (hv : ∀ q∈A,|v q|≤Y) (hw : ∀ q∈A,|w q|≤Y)
    (hx : ∀ q∈A,|x q|≤P) (hy : ∀ q∈A,|y q|≤Q) (hc : ∀ q∈A,|c q|≤C) :
    let raw := ∑ q∈A,(b q*((1-a*k q)*(l q+r q+u q+v q+w q+c q+3*x q*y q+(x q)^3)-3*k q*(y q+(x q)^2)))
    let linear := ∑ q∈A,(l q+r q)
    |(linear-raw)/h|≤((2*Z)*((A.card:ℝ)*D+a*K)+(3*Y)*B*(A.card:ℝ)+B*((A.card:ℝ)*(C+3*P*Q+P^3)+3*(Q+P^2)*K))/h := by
  intro raw linear
  let err := fun q=>b q*((1-a*k q)*(c q+3*x q*y q+(x q)^3)-3*k q*(y q+(x q)^2))
  have hErr : ∑ q∈A,|err q|≤B*((A.card:ℝ)*(C+3*P*Q+P^3)+3*(Q+P^2)*K) :=
    degree_gate_signed_third_nonlinear_with_denom A b k x y c a B P Q K C hB hP hQ ha
      (fun q hq=>(hb q hq).1) hk hx hy hc hK
  have hf := degree_gate_signed_any_row A k b l r u v w err a h Z Y B D K _ ha hh
    hZ hY hB hk hb hK hl hr hu hv hw hErr
  have hEq : raw=(∑ q∈A,(b q*(1-a*k q)*(l q+r q+u q+v q+w q)+err q)) := by
    unfold raw
    exact Finset.sum_congr rfl (fun q _=>by dsimp [err]; ring)
  rw [hEq]
  exact hf

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
