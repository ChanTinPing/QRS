module

public import SATDotRayRate
public import SATDotRayDiagonal
@[expose] public section

noncomputable section
namespace Response.SATSign.Middle.NorthFinite.Atom.Markov.Schur
open Finset
open Response.SAT Response.SATSign.DotMoment
open Response.SATModel.Boundary (prior rate)
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

def fromRay (i : RayIndex) : Ix := (rayS i,rayT i)
theorem boxSum (f : Ix → ℝ) :
    (∑ a ∈ box, f a) = ∑ i : RayIndex, f (fromRay i) := by
  symm
  apply sum_bij (fun i _ => fromRay i)
  · intro i _
    simp only [box,fromRay,mem_product,mem_range,rayS,rayT]
    omega
  · intro i _ j _ h
    simp only [fromRay,Prod.mk.injEq,rayS,rayT] at h
    apply Fin.ext
    omega
  · rintro ⟨s,t⟩ ha
    simp only [box,mem_product,mem_range] at ha
    refine ⟨⟨s*26+t,by omega⟩,mem_univ _,?_⟩
    simp only [fromRay,rayS,rayT,Prod.mk.injEq]
    omega
  · exact fun _ _ => rfl

def E (ν : ChannelLaw) := Flux.energy 96 26 (Flux.response ν)
def N (ν : ChannelLaw) := Flux.charge 96 26 (Flux.response ν) (Flux.response ν)
def minusDue (ν : ChannelLaw) (a b : Ix) :=
  y ν a * Flux.matrix a.1 a.2 b.1 b.2 * y ν b / rad a
theorem E_eq (ν : ChannelLaw) : E ν = ∑ a ∈ box, y ν a^2/rad a := by
  rw [box,sum_product];rfl
theorem N_eq (ν : ChannelLaw) : N ν = ∑ a ∈ box, ∑ b ∈ box, minusDue ν a b := by
  simp only [box,sum_product,N,Flux.charge,mul_sum,sum_div,minusDue,y,rad,mul_assoc]

theorem right (ν : ChannelLaw) (hc : Calibrated prior ν) (i : RayIndex) :
    rayWeight i * yLoss rayR (rayOld i) (rayX ν i) = debit ν (fromRay i) := by
  have hm := calibrated_gram_moment hc (rayS i+2) (rayT i)
  have hx := (gramOldMoment_nonneg _ _).trans hm
  rw [rayWeight,yLoss,rayOld,rayX,jointDefect,rayK,show ∀ a b : ℝ, a + (b - a) = b by intros;ring,Real.sqrt_sq hx]
  unfold debit fromRay rad weight old value rayV
  push_cast
  ring

theorem read_ij (ν : ChannelLaw) (i j : RayIndex) :
    envelope Arms.w Arms.u Arms.v toll i j * rayX ν i * rayX ν j =
    scaleEta * rent (y ν) (fromRay i) (fromRay j) +
    scaleEta * minusDue ν (fromRay i) (fromRay j) +
    if i=j then scaleEta*rentD ν (fromRay i) +
      (scaleEta*0.00030)*(y ν (fromRay i)^2/rad (fromRay i)) else 0 := by
  by_cases h : i=j
  · subst j
    simp only [envelope,ite_true,both,rent,minusDue,rentD,toll,pos,Flux.matrix,
      fromRay,rad,y,Flux.response,rayX]
    ring
  · simp only [envelope,h,ite_false,both,rent,minusDue,pos,Flux.matrix,
      fromRay,rad,y,Flux.response,rayX]
    ring

theorem finite_identity {ν : ChannelLaw} (hc : Calibrated prior ν) (c : ℝ) :
    score (envelope Arms.w Arms.u Arms.v toll) (fun _ => 0) rayWeight rayOld rayR c (rayX ν) =
    scaleEta * (rentI ν + N ν + 0.00030*E ν) + costI ν + c := by
  unfold score form
  simp only [read_ij,right ν hc,zero_mul,sum_const_zero,sum_add_distrib,sum_ite_eq,
    mem_univ,ite_true]
  simp only [costI,coreD,rentI,E_eq,N_eq,boxSum,←mul_sum,sum_sub_distrib]
  ring

#print axioms finite_identity
end Response.SATSign.Middle.NorthFinite.Atom.Markov.Schur

