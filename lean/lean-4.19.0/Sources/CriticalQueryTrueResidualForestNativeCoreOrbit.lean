module

public import CriticalQueryTrueResidualForestNativeCoreOrientation
public import CriticalQueryTrueResidualForestCyclicInducedWeight
public import CriticalQueryTrueResidualForestNativeJansonActual
public import CriticalQueryTrueResidualForestCyclicInducedWeight
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev forestOrientedCycleFiber (G : SimpleGraph V) (n : ℕ) [NeZero n] (F : Finset V) :=
  {f : Fin n→V // Function.Injective f ∧ (∀ i,G.Adj (f i) (f (i+1))) ∧ univ.image f=F}

theorem forest_chordless_oriented_fiber_card (G : SimpleGraph V) (m : ℕ) (hm : 3≤m+2)
    (e : Fin (m+2)↪V)
    (hA : ∀ i,G.Adj (e i) (e (i+1)))
    (hChord : ∀ i j,G.Adj (e i) (e j)→j=i+1 ∨ j=i-1) :
    Fintype.card (forestOrientedCycleFiber G (m+2) (univ.image e))=2*(m+2) := by
  let xmap (a : Fin (m+2)×Bool) (i : Fin (m+2)) := if a.2 then a.1+i else a.1-i
  have hbij (a : Fin (m+2)×Bool) : Function.Bijective (xmap a) := by
    cases ha : a.2
    · refine ⟨fun i j he=>?_,fun u=>⟨a.1-u,?_⟩⟩
      · have H : a.1-i=a.1-j := by simpa [xmap,ha] using he
        exact sub_right_inj.mp H
      · simp [xmap,ha]
    · refine ⟨fun i j he=>?_,fun u=>⟨u-a.1,?_⟩⟩
      · have H : a.1+i=a.1+j := by simpa [xmap,ha] using he
        exact add_left_cancel H
      · simp [xmap,ha,sub_add_cancel,add_comm]
  have hEdge (a : Fin (m+2)×Bool) (i : Fin (m+2)) : G.Adj (e (xmap a i)) (e (xmap a (i+1))) := by
    cases ha : a.2
    · have H := hA (a.1-(i+1))
      have he : a.1-(i+1)+1=a.1-i := by abel
      simpa [xmap,ha,he] using G.symm H
    · simpa [xmap,ha,add_assoc] using hA (a.1+i)
  let encode (a : Fin (m+2)×Bool) : forestOrientedCycleFiber G (m+2) (univ.image e) :=
    ⟨fun i=>e (xmap a i), e.injective.comp (hbij a).1, hEdge a,by
      ext x
      simp only [mem_image,mem_univ,true_and]
      constructor
      · rintro ⟨i,he⟩; exact ⟨xmap a i,he⟩
      · rintro ⟨i,he⟩
        obtain ⟨j,hj⟩ := (hbij a).2 i
        exact ⟨j,(congrArg e hj).trans he⟩⟩
  have ht : Function.Bijective encode := by
    constructor
    · intro a b hab
      have H (i : Fin (m+2)) : xmap a i=xmap b i :=
        e.injective (congrFun (congrArg Subtype.val hab) i)
      have hx (v : Fin (m+2)×Bool) : xmap v 0=v.1 := by unfold xmap; split <;> simp
      have ha : a.1=b.1 := by simpa only [hx] using H 0
      apply Prod.ext ha
      cases hA : a.2 <;> cases hB : b.2 <;> first | rfl | skip
      · have h : a.1-1=a.1+1 := by simpa [xmap,hA,hB,ha] using H 1
        exact False.elim (forest_cycle_both_neighbors_distinct (m+2) hm a.1 h.symm)
      · have h : a.1+1=a.1-1 := by simpa [xmap,hA,hB,ha] using H 1
        exact False.elim (forest_cycle_both_neighbors_distinct (m+2) hm a.1 h)
    · intro z
      let u := Function.invFun e
      let f : Fin (m+2)→Fin (m+2) := fun i=>u (z.val i)
      have he (i : Fin (m+2)) : e (f i)=z.val i := by
        apply Function.invFun_eq
        have hz : z.val i∈univ.image e := by
          have hz' : z.val i∈univ.image z.val := mem_image.mpr ⟨i,mem_univ _,rfl⟩
          exact (congrArg (fun t : Finset V=>z.val i∈t) z.property.2.2).mp hz'
        obtain ⟨j,hj,H⟩ := mem_image.mp hz
        exact ⟨j,H⟩
      have hf : Function.Injective f := fun i j H=>z.property.1 ((he i).symm.trans ((congrArg e H).trans (he j)))
      have HH (i : Fin (m+2)) : f (i+1)=f i+1 ∨ f (i+1)=f i-1 := by
        apply hChord (f i) (f (i+1))
        rw [he,he]
        exact z.property.2.1 i
      obtain ⟨d,h⟩ := forest_cycle_order_is_rotation_or_reflection m f hf HH
      refine ⟨(f 0,d),Subtype.ext (funext (fun i=>?_))⟩
      change e (xmap (f 0,d) i)=z.val i
      rw [←he i]
      congr 1
      cases d <;> simpa [xmap,sub_eq_add_neg] using (h i).symm
  rw [←Fintype.card_congr (Equiv.ofBijective encode ht),Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,mul_comm]

omit [Fintype V] in
theorem forest_chordless_oriented_fiber_is_induced (G : SimpleGraph V) (m : ℕ)
    (e : Fin (m+2)↪V)
    (hChord : ∀ (i j : Fin (m+2)),G.Adj (e i) (e j)→j=i+1 ∨ j=i-1)
    (z : forestOrientedCycleFiber G (m+2) (univ.image e)) :
    forestInducedTape G z.val := by
  let u := Function.invFun e
  let f : Fin (m+2)→Fin (m+2) := fun i=>u (z.val i)
  have he (i : Fin (m+2)) : e (f i)=z.val i := by
    apply Function.invFun_eq
    have hz : z.val i∈univ.image e := by
        have hz' : z.val i∈univ.image z.val := mem_image.mpr ⟨i,mem_univ _,rfl⟩
        exact (congrArg (fun t : Finset V=>z.val i∈t) z.property.2.2).mp hz'
    obtain ⟨j,hj,H⟩ := mem_image.mp hz
    exact ⟨j,H⟩
  have hf : Function.Injective f := fun i j H=>z.property.1 ((he i).symm.trans ((congrArg e H).trans (he j)))
  have HH (i : Fin (m+2)) : f (i+1)=f i+1 ∨ f (i+1)=f i-1 := by
    apply hChord (f i) (f (i+1))
    rw [he,he]
    exact z.property.2.1 i
  obtain ⟨d,hd⟩ := forest_cycle_order_is_rotation_or_reflection m f hf HH
  refine ⟨z.property.1,?_⟩
  rintro ⟨i,j,hi,hij⟩
  have H := hChord (f i) (f j) (by rw [he,he]; exact hij)
  obtain ⟨hij0,hij1,hij2⟩ := hi
  have hnA : j≠i+1 := Ne.symm hij1
  rcases H with h|h
  all_goals
    rw [hd i,hd j] at h
    cases hd' : d
    · simp only [hd',Bool.false_eq_true,if_false] at h
      first
      | apply hij2; have he := congrArg (fun x : Fin (m+2)=>f 0-x+1) h; simpa only [show f 0-(f 0+ -j)+1=j+1 by abel,show f 0-(f 0+ -i+1)+1=i by abel] using he
      | apply hnA; have he := congrArg (fun x : Fin (m+2)=>f 0-x) h; simpa only [show f 0-(f 0+ -j)=j by abel,show f 0-(f 0+ -i-1)=i+1 by abel] using he
    · simp only [hd',if_true] at h
      first
      | apply hnA; rw [add_assoc] at h; exact add_left_cancel h
      | apply hij2; have he := congrArg (fun x : Fin (m+2)=>x+1) h; dsimp only at he; rw [sub_add_cancel,add_assoc] at he; exact add_left_cancel he

#print axioms forest_chordless_oriented_fiber_is_induced
#print axioms forest_chordless_oriented_fiber_card
end
end JSP960.CriticalQuery.FixedSample
