module

public import CriticalQueryReferenceRefiningMGF
@[expose] public section

namespace JSP960.CriticalQuery.Reference
open Finset Predictable
noncomputable section
variable {Ω Y : Type*} [Fintype Ω] [Fintype Y] [DecidableEq Y]

theorem reference_event_fiber_test (p : FiniteLaw Ω) (q : FiniteLaw Y) (Z : Ω→Prop) [DecidablePred Z]
    (f : Ω→Y) (w : Y→ℝ)
    (h : ∀ a,eventProb p (fun x => Z x ∧ f x=a)=eventProb p Z * q.mass a) :
      (∑ x∈univ.filter Z,p.mass x*w (f x))=eventProb p Z*pathMean q w := by
  classical
  let U := (univ : Finset Ω).filter Z
  have hMaps : ∀ x∈U,f x∈(univ : Finset Y) := fun _ _ => mem_univ _
  change (∑ x∈U,p.mass x*w (f x))=_
  rw [←sum_fiberwise_of_maps_to hMaps,pathMean,mul_sum]
  apply sum_congr rfl
  intro y _
  have he : U.filter (fun x => f x=y)=univ.filter (fun x => Z x∧f x=y) := by
    ext x
    simp [U]
  rw [he,←mul_assoc,←h y]
  have hs : (∑ x∈univ.filter (fun x => Z x∧f x=y),p.mass x) =
      eventProb p (fun x => Z x∧f x=y) := by
    rw [sum_filter,eventProb]
    exact sum_congr rfl (fun x _ => by by_cases hx : Z x∧f x=y <;> simp [hx])
  rw [←hs,sum_mul]
  apply sum_congr rfl
  intro x hx
  rw [(mem_filter.mp hx).2.2]

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem reference_fifo_next_birth_fiber_mgf
    (R : Finset V) (roots : List V) (cap n : ℕ) (q : ℝ) (hp : 0<q) (hq : q<1)
    (x : Finset V→Bool) (v : V) (S : Finset V) (hv : v∉S) (θ : ℝ) (hθ : |θ|≤1) :
    let F := referenceFIFO R roots cap
    let t := F.run x n refFIFOStart
    let p := bitField (E:=Finset V) q hp.le hq.le
    let T := F.readTrace x n refFIFOStart
    let Z (y : Finset V→Bool) := F.readTrace y n refFIFOStart=T
    let row (y : Finset V→Bool) (u : ↥S) := y {v,u.val}
    let w (z : ↥S→Bool) := Real.exp (θ*(referenceBirthCount z-q*(S.card:ℝ)))
    t.scan=none → v∉t.processed → Disjoint S t.processed →
    (∑ y∈univ.filter Z,p.mass y*w (row y)) ≤
      Real.exp (θ^2*q*(S.card:ℝ)) * eventProb p Z := by
  classical
  dsimp only
  intro hScan hvP hSP
  let F := referenceFIFO R roots cap
  let p := bitField (E:=Finset V) q hp.le hq.le
  let Z (y : Finset V→Bool) := F.readTrace y n refFIFOStart=F.readTrace x n refFIFOStart
  let r := bitField (E:=↥S) q hp.le hq.le
  let row (y : Finset V→Bool) (u : ↥S) := y {v,u.val}
  let w (z : ↥S→Bool) := Real.exp (θ*(referenceBirthCount z-q*(S.card:ℝ)))
  have hZ : 0<eventProb p Z := eventProb_of_positive_atom _ _ x rfl (er_bit_atom_positive hp hq x)
  have h (a : ↥S→Bool) :
      eventProb p (fun y => Z y∧row y=a)=eventProb p Z*r.mass a := by
    have H := reference_fifo_next_birth_row_iid R roots cap n q hp hq x v S hv hScan hvP hSP (·=a)
    have H' := (div_eq_iff hZ.ne').mp H
    have he : eventProb r (fun z => z=a)=r.mass a := by
      unfold eventProb
      rw [Finset.sum_eq_single a]
      · simp
      · intro z _ hz; simp [hz]
      · simp
    change _=eventProb r (·=a)*eventProb p Z at H'
    rwa [he,mul_comm] at H'
  have hb := reference_birth_mgf (E:=↥S) q hp.le hq.le θ hθ
  rw [Fintype.card_coe] at hb
  change pathMean r w≤_ at hb
  change (∑ y∈univ.filter Z,p.mass y*w (row y))≤_
  rw [reference_event_fiber_test p r Z row w h,mul_comm]
  exact mul_le_mul_of_nonneg_right hb hZ.le

end
end JSP960.CriticalQuery.Reference
