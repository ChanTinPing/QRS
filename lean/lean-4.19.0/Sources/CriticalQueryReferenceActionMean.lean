module

public import CriticalQueryReferenceActionMeanBirth
@[expose] public section

namespace JSP960.CriticalQuery.Reference
open Finset
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem referenceAction_mean_gain_fiber (R : Finset V) (g : RefFIFOState V→Prop)
    (q : ℝ) (hp : 0<q) (hq : q<1) (i : ℕ) (x : Finset V→Bool) :
    let p := bitField (E:=Finset V) q hp.le hq.le
    let Z := fun y => referenceActionTape R g i y=referenceActionTape R g i x
    let G := fun y => ((referenceActionState R g y (i+1)).found.card:ℝ)-
      (referenceActionState R g y i).found.card
    (∑ y∈univ.filter Z,p.mass y*G y)≤(1+R.card*q)*eventProb p Z := by
  classical
  dsimp only
  let p := bitField (E:=Finset V) q hp.le hq.le
  let Z := fun y => referenceActionTape R g i y=referenceActionTape R g i x
  let G := fun y => ((referenceActionState R g y (i+1)).found.card:ℝ)-
      (referenceActionState R g y i).found.card
  let s := referenceActionState R g x i
  have hZ (y : Finset V→Bool) (hy : y∈univ.filter Z) : referenceActionState R g y i=s :=
    referenceActionState_known R g i y x (mem_filter.mp hy).2
  have hEvent : (∑ y∈univ.filter Z,p.mass y)=eventProb p Z := by
    rw [eventProb,sum_filter]
    apply sum_congr rfl
    intro y _
    by_cases H : referenceActionTape R g i y=referenceActionTape R g i x <;> simp [Z,H]
  change (∑ y∈univ.filter Z,p.mass y*G y)≤(1+R.card*q)*eventProb p Z
  by_cases hRun : g s ∧ s.processed.card<R.card
  · cases hQ : s.queue with
    | nil =>
      have hGain (y) (hy : y∈univ.filter Z) : G y=1 := by
        have he := hZ y hy
        have H := referenceAction_root_coordinates R g y i (by rwa [he]) (by rwa [he])
        have HC := congrArg Prod.snd H
        change (referenceActionState R g y (i+1)).found.card=(referenceActionState R g y i).found.card+1 at HC
        simp [G,HC]
      simp only [sum_congr rfl (fun y hy => congrArg (p.mass y * ·) (hGain y hy)),mul_one,hEvent]
      exact le_mul_of_one_le_left (eventProb_nonneg _ _) (by linarith [mul_nonneg (show (0:ℝ)≤R.card by positivity) hp.le])
    | cons v L =>
      let S := R\s.found
      have hGain (y) (hy : y∈univ.filter Z) : G y=∑ u∈S,if y {v,u}=true then (1:ℝ) else 0 := by
        have he := hZ y hy
        have H := referenceAction_pop_coordinates R g y i (by rwa [he]) v L (by rwa [he])
        dsimp only at H
        have HC := congrArg Prod.snd H
        change (referenceActionState R g y (i+1)).found.card=(referenceActionState R g y i).found.card+
          ((R\(referenceActionState R g y i).found).filter (fun u=>y {v,u}=true)).card at HC
        simp only [G,HC,Nat.cast_add,add_sub_cancel_left,he]
        change ((S.filter (fun u=>y {v,u}=true)).card:ℝ)=_
        simp [←sum_filter]
      have H :
          (∑ y∈univ.filter Z,p.mass y*G y)=
          ∑ u∈S,eventProb p (fun y => Z y∧y {v,u}=true) := by
        calc
          _ = ∑ y∈univ.filter Z,∑ u∈S,p.mass y*(if y {v,u}=true then (1:ℝ) else 0) := by
            exact sum_congr rfl (fun y hy=>by rw [hGain y hy,mul_sum])
          _ = _ := by
            rw [sum_comm]
            apply sum_congr rfl
            intro u _
            rw [sum_filter,eventProb]
            exact sum_congr rfl (fun y _ => by
              by_cases H0 : referenceActionTape R g i y=referenceActionTape R g i x <;>
                by_cases H1 : y {v,u}=true <;> simp [Z,H0,H1])
      rw [H]
      have hB (u) (hu : u∈S) := referenceAction_birth_indicator R g q hp hq i x v L hQ u hu
      rw [sum_congr rfl hB,sum_const,nsmul_eq_mul]
      have hS : (S.card:ℝ)≤R.card := by exact_mod_cast card_le_card (show S⊆R from sdiff_subset)
      calc
        _ = ((S.card:ℝ)*q)*eventProb p Z := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_right hS hp.le]) (eventProb_nonneg _ _)
  · have hGain (y) (hy : y∈univ.filter Z) : G y=0 := by
      have he := hZ y hy
      have hStop : ¬(g (referenceActionState R g y i) ∧
          (referenceActionState R g y i).processed.card<R.card) := by rwa [he]
      simp [G,referenceActionState_freeze R g y i hStop]
    simp only [sum_congr rfl (fun y hy => congrArg (p.mass y * ·) (hGain y hy)),mul_zero,sum_const_zero]
    exact mul_nonneg (by positivity) (eventProb_nonneg _ _)

/-- Mean total discovery budget valid at every finite action horizon,
including overshoots and subsequent padding. -/
theorem referenceAction_mean_discovered_le (R : Finset V) (g : RefFIFOState V→Prop)
    (q : ℝ) (hp : 0<q) (hq : q<1) (i : ℕ) :
    mean (bitField (E:=Finset V) q hp.le hq.le) (fun x=>((referenceActionState R g x i).found.card:ℝ))≤
      (i:ℝ)*(1+R.card*q) := by
  classical
  let p := bitField (E:=Finset V) q hp.le hq.le
  let D i := fun x : Finset V→Bool=>((referenceActionState R g x i).found.card:ℝ)
  change mean p (D i)≤_
  induction i with
  | zero => simp [D,mean,referenceActionState,referenceActionTime,AnchoredExposure.run,refFIFOStart]
  | succ i ih =>
    let T := referenceActionTape R g i
    let X := (univ : Finset (Finset V→Bool)).image T
    have hSum (x : Finset V→Bool) (_ : x∈(univ : Finset (Finset V→Bool))) : T x∈X :=
      mem_image.mpr ⟨x,mem_univ _,rfl⟩
    have H :
        (∑ x,p.mass x*(D (i+1) x-D i x))≤1+R.card*q := by
      rw [←sum_fiberwise_of_maps_to hSum]
      calc
        _ ≤ ∑ t∈X,(1+R.card*q)*∑ x∈univ.filter (fun x=>T x=t),p.mass x := by
          apply sum_le_sum
          intro t ht
          obtain ⟨x,_,rfl⟩ := mem_image.mp ht
          have hw := referenceAction_mean_gain_fiber R g q hp hq i x
          dsimp only at hw
          have hEv : eventProb p (fun y=>T y=T x)=∑ y∈univ.filter (fun y=>T y=T x),p.mass y := by
            rw [eventProb,sum_filter]
            apply sum_congr rfl
            intro y _
            by_cases H : T y=T x <;> simp [H]
          rw [hEv] at hw
          exact hw
        _ = _ := by rw [←mul_sum,sum_fiberwise_of_maps_to hSum,p.total,mul_one]
    have hM : mean p (D (i+1))-mean p (D i)≤1+R.card*q := by
      simpa only [mul_sub,sum_sub_distrib,mean] using H
    rw [Nat.cast_succ]
    linarith only [ih,hM]

end
end JSP960.CriticalQuery.Reference
