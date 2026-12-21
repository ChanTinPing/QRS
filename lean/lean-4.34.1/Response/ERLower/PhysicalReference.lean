module

public import Response.ERLower.SingleVolume
public import Response.ERLower.PairPortfolio
@[expose] public section

/-! The physical matching used for the entropy comparison and that
used by the ordinary endpoint decoder are the same observable. -/
open Fintype Finset Real Equiv Response.ER Response.ER.Probe Response.ER.Profile
open scoped Classical
noncomputable section
namespace Response.ERLower
open Response.SATGraph PairingOrbit

variable {m h : ℕ}

def standardPartial (m h : ℕ) : Untyped (Profile.Slots m) where
  adj x y := x.1.val<m-h ∧ x.1=y.1 ∧ x.2≠y.2
  symm := by rintro x y ⟨hx,h,hn⟩; exact ⟨h ▸ hx,h.symm,hn.symm⟩
  loopless := fun _ h => h.2.2 rfl
  unique := by
    rintro ⟨i,b⟩ ⟨j,c⟩ ⟨l,d⟩ ⟨_,hc,hbc⟩ ⟨_,hd,hbd⟩
    dsimp at hc hd hbc hbd
    subst j; subst l
    cases b <;> cases c <;> cases d <;> simp_all
  typed := fun _ => rfl

def erasedFromPerm (h : ℕ) (e : Perm (Profile.Slots m)) : Untyped (Profile.Slots m) :=
  PairingOrbit.move (standardPartial m h) ⟨e,fun _ => rfl⟩

private theorem standard_hole (x : Profile.Slots m) :
    (standardPartial m h).Hole x ↔ m-h≤x.1.val := by
  constructor
  · intro hh
    by_contra! hn
    exact hh (x.1,!x.2) (by simp [standardPartial,hn])
  · intro hn y hy
    exact (not_lt_of_ge hn) hy.1

theorem erased_mem (e : Perm (Profile.Slots m)) (x y : Profile.Slots m) :
    (erasedFromPerm h e).adj x y ↔ x≠y ∧ ({x,y} : Finset (Profile.Slots m))∈prefixPairs h e := by
  constructor
  · rintro ⟨hp,hi,hb⟩
    let i := (e.symm x).1
    have hmem : i ∈ univ.filter (fun z : Fin m => z.val < m-h) := by simp [i,hp]
    have hn : x≠y := by rintro rfl; exact hb rfl
    refine ⟨hn,mem_image.mpr ⟨i,hmem,?_⟩⟩
    generalize hx : e.symm x = X at hi hb
    generalize hy : e.symm y = Y at hi hb
    have hX : e X=x := by rw [← hx,apply_symm_apply]
    have hY : e Y=y := by rw [← hy,apply_symm_apply]
    have hiEq : i=X.1 := by unfold i; rw [hx]
    rw [hiEq]
    obtain ⟨u,b⟩ := X
    obtain ⟨v,c⟩ := Y
    dsimp at hi hb
    subst v
    rw [← hX,← hY]
    cases b <;> cases c <;> simp_all [pair_comm]
  · rintro ⟨hne,h⟩
    obtain ⟨i,hi,he⟩ := mem_image.mp h
    have hx : x∈({e (i,false),e (i,true)} : Finset (Profile.Slots m)) := by rw [he]; simp
    have hy : y∈({e (i,false),e (i,true)} : Finset (Profile.Slots m)) := by rw [he]; simp
    have hp := (mem_filter.mp hi).2
    simp only [mem_insert,mem_singleton] at hx hy
    rcases hx with hx|hx <;> rcases hy with hy|hy
    · exact False.elim (hne (hx.trans hy.symm))
    · rw [hx,hy]
      simp [erasedFromPerm,PairingOrbit.move,standardPartial,hp]
    · rw [hx,hy]
      simp [erasedFromPerm,PairingOrbit.move,standardPartial,hp]
    · exact False.elim (hne (hx.trans hy.symm))

theorem erased_stock (e : Perm (Profile.Slots m)) (hh : h≤m) :
    (erasedFromPerm h e).stock ()=2*h := by
  let L := {i : Fin m // m-h ≤ i.val}
  let K := (erasedFromPerm h e).Supply ()
  have hbot (x : Profile.Slots m) : (erasedFromPerm h e).Hole (e x) ↔ m-h≤x.1.val := by
    rw [← standard_hole (h:=h) x]
    constructor
    · intro hx y hy
      apply hx (e y)
      simpa [erasedFromPerm,PairingOrbit.move] using hy
    · intro hx y hy
      apply hx (e.symm y)
      simpa [erasedFromPerm,PairingOrbit.move] using hy
  let E : L × Bool ≃ K :=
    { toFun := fun a => ⟨e (a.1.val,a.2),rfl,(hbot _).mpr a.1.property⟩
      invFun := fun x => ⟨⟨(e.symm x.val).1,(hbot (e.symm x.val)).mp (by simpa only [apply_symm_apply] using x.property.2)⟩,(e.symm x.val).2⟩
      left_inv := by rintro ⟨⟨i,hi⟩,b⟩; simp
      right_inv := by intro x; apply Subtype.ext; simp }
  have hL : card L=h := by
    have he : (univ.filter (fun i : Fin m => m-h ≤ i.val))=
      (univ.filter (fun i : Fin m => i.val<m-h))ᶜ := by
      ext i; simp only [mem_filter,mem_univ,true_and,mem_compl,not_lt]
    rw [show card L=(univ.filter (fun i : Fin m => m-h ≤ i.val)).card by
      simp [L,Fintype.card_subtype],he,card_compl,Fintype.card_fin,prefix_index_card]
    omega
  have hc : card K=2*h := by
    rw [← card_congr E,Fintype.card_prod,hL,Fintype.card_bool,Nat.mul_comm]
  unfold Pairing.stock
  convert hc using 1
  exact congrArg (@Fintype.card K) (Subsingleton.elim _ _)

def physicalPairing (h : ℕ) (hh : h≤m) (P : ObservedPairs m h) :
    OrdinaryPool (Profile.Slots m) (2*h) := by
  let e : PairCompletions P := Classical.choice inferInstance
  exact ⟨erasedFromPerm h e.val,funext fun s => by cases s; exact erased_stock e.val hh⟩

theorem pairAdj_read {hh : h≤m} (P : ObservedPairs m h) (x y : Profile.Slots m) :
    (physicalPairing h hh P).val.adj x y ↔ x≠y ∧ ({x,y} : Finset (Profile.Slots m))∈P.val := by
  let e : PairCompletions P := Classical.choice inferInstance
  change (erasedFromPerm h e.val).adj x y ↔ _
  have he : prefixPairs h e.val=P.val := congrArg Subtype.val e.property
  rw [erased_mem,he]

theorem physicalPairing_inj (hh : h≤m) : Function.Injective (physicalPairing h hh) := by
  intro P Q hPQ
  apply Subtype.ext
  ext a
  constructor
  · intro ha
    obtain ⟨e,he⟩ := P.property
    rw [← he] at ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    have hv : (physicalPairing h hh P).val.adj (e (i,false)) (e (i,true)) := by
      apply (pairAdj_read P _ _).mpr
      exact ⟨fun h => Bool.false_ne_true (congrArg Prod.snd (e.injective h)),
        he ▸ mem_image.mpr ⟨i,hi,rfl⟩⟩
    rw [hPQ] at hv
    exact ((pairAdj_read Q _ _).mp hv).2
  · intro ha
    obtain ⟨e,he⟩ := Q.property
    rw [← he] at ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    have hv : (physicalPairing h hh Q).val.adj (e (i,false)) (e (i,true)) := by
      apply (pairAdj_read Q _ _).mpr
      exact ⟨fun h => Bool.false_ne_true (congrArg Prod.snd (e.injective h)),
        he ▸ mem_image.mpr ⟨i,hi,rfl⟩⟩
    rw [← hPQ] at hv
    exact ((pairAdj_read P _ _).mp hv).2

theorem physicalPairing_surj (hh : h≤m) : Function.Surjective (physicalPairing h hh) := by
  intro Q
  let R := erasedFromPerm h (Equiv.refl (Profile.Slots m))
  have hS : R.stock=Q.val.stock := by
    rw [Q.property]
    funext a; cases a
    exact erased_stock (Equiv.refl (Profile.Slots m)) hh
  obtain ⟨d,_,hd⟩ := Pairing.conjugate R Q.val (fun _ => rfl) hS
  have he : erasedFromPerm h d=Q.val := by
    have hR : R=standardPartial m h := by apply Pairing.ext; intros; rfl
    rw [hR] at hd
    exact (PairingOrbit.move_iff _ _ ⟨d,fun _ => rfl⟩).mpr hd
  refine ⟨observedPairs h d,Subtype.ext ?_⟩
  apply Pairing.ext
  intro x y
  rw [pairAdj_read,← he,erased_mem]
  rfl

def physicalPairingEquiv (hh : h≤m) : ObservedPairs m h ≃ OrdinaryPool (Profile.Slots m) (2*h) :=
  Equiv.ofBijective _ ⟨physicalPairing_inj hh,physicalPairing_surj hh⟩

theorem decoder_reference_volume (hh : h≤m) :
    log (card (ObservedPairs m h):ℝ)=singleVolume (m-h) (2*h) := by
  let Q := physicalPairing h hh (observedPairs h (Equiv.refl _))
  have hQ : Q.val.stock ()=2*h := congrFun Q.property ()
  have hR : Q.val.roots ()=m-h := by
    have K := total_slots Q.val
    simp only [totalHoles,totalPairs,Fintype.sum_unique] at K
    change card (Profile.Slots m) = Q.val.stock () + 2*Q.val.roots () at K
    simp only [Profile.Slots,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,hQ] at K
    omega
  have H := single_pool_volume Q.val
  rw [hQ,hR] at H
  rw [card_congr (physicalPairingEquiv hh)]
  exact H

theorem ordinaryPhysicalNonempty (hh : h≤m) : Nonempty (OrdinaryPool (Profile.Slots m) (2*h)) :=
  ⟨physicalPairing h hh (observedPairs h (Equiv.refl _))⟩

theorem physicalReference_eq (hh : h≤m) :
    push (uniform (ObservedPairs m h)) (physicalPairing h hh) =
      @Probe.uniform _ _ (ordinaryPhysicalNonempty hh) := by
  let E := physicalPairingEquiv hh
  apply law_ext
  intro f
  rw [avg_push]
  unfold avg
  simp only [Probe.uniform,card_congr E]
  exact Equiv.sum_comp E (fun x => (card (OrdinaryPool (Profile.Slots m) (2*h)):ℝ)⁻¹*f x)

theorem flatCost_physical (hh : h≤m) (q : Probe.Law (ObservedPairs m h)) :
    flatCost (push q (physicalPairing h hh))=flatCost q := by
  unfold flatCost
  rw [← card_congr (physicalPairingEquiv hh),entropy_push_eq]
  exact fun x y _ _ hp => physicalPairing_inj hh hp

end Response.ERLower

#print axioms Response.ERLower.physicalPairingEquiv
#print axioms Response.ERLower.decoder_reference_volume
#print axioms Response.ERLower.physicalReference_eq
#print axioms Response.ERLower.flatCost_physical
