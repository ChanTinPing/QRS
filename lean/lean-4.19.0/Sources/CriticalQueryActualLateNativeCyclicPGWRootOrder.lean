module

public import CriticalQueryActualLateNativeCyclicPGWSeedMass
public import CriticalQueryTrueResidualForestNativeCoreOrbit
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

set_option maxHeartbeats 4500000 in
theorem native_pgw_ring_profile_order_encoding
    (G : SimpleGraph V) {L : ℕ} (j : Fin L→ℕ)
    (base : ∀ l : Fin L,Fin (j l)→(Fin (l.val+4)↪V))
    (hbAdj : ∀ l a i,G.Adj (base l a i) (base l a (i+1)))
    (hbChord : ∀ l a i k,G.Adj (base l a i) (base l a k)→k=i+1∨k=i-1) :
    let f := fun (l : Fin L) (a : Fin (j l))=>univ.image (base l a)
    let Ω := {w : (∀ l : Fin L,Fin (j l)→(Fin (l.val+4)↪V)) //
      (∀ l a i,G.Adj (w l a i) (w l a (i+1))) ∧
      (∀ l,Function.Injective (fun a=>univ.image (w l a))) ∧
      (∀ l a,∃ b,univ.image (w l a)=f l b)}
    Nonempty (Ω↪nativePgwSeedOrderCode j) := by
  intro f Ω
  let m (w : Ω) (l : Fin L) (a : Fin (j l)) : Fin (j l) := (w.property.2.2 l a).choose
  have hm (w : Ω) (l : Fin L) (a : Fin (j l)) : univ.image (w.val l a)=f l (m w l a) :=
    (w.property.2.2 l a).choose_spec
  have hmI (w : Ω) (l : Fin L) : Function.Injective (m w l) := by
    intro a b h
    exact w.property.2.1 l ((hm w l a).trans ((congrArg (f l) h).trans (hm w l b).symm))
  let p (w : Ω) (l : Fin L) : Equiv.Perm (Fin (j l)) :=
    Equiv.ofBijective (m w l) (Finite.injective_iff_bijective.mp (hmI w l))
  let o (l : Fin L) (b : Fin (j l)) :
      forestOrientedCycleFiber G (l.val+4) (f l b)≃Fin (2*(l.val+4)) :=
    (Fintype.equivFin _).trans (finCongr
      (forest_chordless_oriented_fiber_card G (l.val+2) (by omega) (base l b)
        (hbAdj l b) (hbChord l b)))
  let leaf (w : Ω) (l : Fin L) (a : Fin (j l)) :
      forestOrientedCycleFiber G (l.val+4) (f l (m w l a)) :=
    ⟨w.val l a,(w.val l a).injective,w.property.1 l a,hm w l a⟩
  let encode (w : Ω) : nativePgwSeedOrderCode j :=
    fun l=>(p w l,fun a=>o l (m w l a) (leaf w l a))
  refine ⟨⟨encode,?_⟩⟩
  intro u v h
  apply Subtype.ext
  funext l a
  have hl := congrFun (show (fun l=>encode u l)=(fun l=>encode v l) from h) l
  have hp : m u l a=m v l a := congrArg (fun Q=>Q.1 a) hl
  have hr : o l (m u l a) (leaf u l a)=o l (m v l a) (leaf v l a) := congrArg (fun Q=>Q.2 a) hl
  have hLeaf : (leaf u l a).val=(leaf v l a).val := by
    have H : (leaf u l a).val = ((o l (m u l a)).symm
        (o l (m v l a) (leaf v l a))).val := by rw [←hr,Equiv.symm_apply_apply]
    rw [H]
    have he : ∀ (b₁ b₂ : Fin (j l)) (hb : b₁=b₂) (z : Fin (2*(l.val+4))),
        ((o l b₁).symm z).val=((o l b₂).symm z).val := by intro a b h z; subst b; rfl
    rw [he _ _ hp,Equiv.symm_apply_apply]
  exact Function.Embedding.ext (congrFun hLeaf)

#print axioms native_pgw_ring_profile_order_encoding
end
end JSP960.CriticalQuery.FixedSample

