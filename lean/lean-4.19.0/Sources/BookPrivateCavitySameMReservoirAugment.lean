module

public import BookPrivateCavitySameMReservoirParityError
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.Reservoir
open scoped BigOperators
variable {E K : Type*} [DecidableEq E] [DecidableEq K]

def exactRoster (L : Finset E) (A : Finset K) (C : K→Finset E) (k : ℕ) : Finset (Finset E) :=
  L.powerset.filter (fun I => Compatible A C I ∧ I.card=k)

def addableSites (L : Finset E) (A : Finset K) (C : K→Finset E) (I : Finset E) : Finset E :=
  (L\I).filter (fun e => Compatible A C (insert e I))

def pairedRoster (F : Finset (Finset E)) (g : Finset E → Finset E) :
    Finset (Finset E × E) := F.biUnion (fun I => ({I} : Finset (Finset E)) ×ˢ g I)

omit [DecidableEq K] in
theorem pairedRoster_mem (F : Finset (Finset E)) (g : Finset E → Finset E) (p : Finset E×E) :
    p∈pairedRoster F g ↔ p.1∈F ∧ p.2∈g p.1 := by
  unfold pairedRoster
  constructor
  · intro h
    obtain ⟨I,hI,hp⟩ := Finset.mem_biUnion.mp h
    obtain ⟨hh,hQ⟩ := Finset.mem_product.mp hp
    have he := Finset.mem_singleton.mp hh
    exact ⟨he ▸ hI,he ▸ hQ⟩
  · intro h
    exact Finset.mem_biUnion.mpr ⟨p.1,h.1,Finset.mem_product.mpr ⟨Finset.mem_singleton_self _,h.2⟩⟩

omit [DecidableEq K] in
theorem pairedRoster_card (F : Finset (Finset E)) (g : Finset E → Finset E) :
    (pairedRoster F g).card=∑ I∈F,(g I).card := by
  unfold pairedRoster
  rw [Finset.card_biUnion]
  · simp [Finset.card_product]
  · intro I _ J _ hIJ
    refine Finset.disjoint_left.mpr fun p hp hq => hIJ ?_
    have hi := Finset.mem_singleton.mp (Finset.mem_product.mp hp).1
    have hj := Finset.mem_singleton.mp (Finset.mem_product.mp hq).1
    exact hi.symm.trans hj

omit [DecidableEq K] in
theorem exactRoster_mem (L : Finset E) (A : Finset K) (C : K→Finset E) (k : ℕ) (I : Finset E) :
    I∈exactRoster L A C k ↔ I⊆L ∧ Compatible A C I ∧ I.card=k := by
  simp [exactRoster,Finset.mem_powerset]

omit [DecidableEq K] [DecidableEq E] in
theorem compatible_mono (A : Finset K) (C : K→Finset E) (I J : Finset E) (hJ : Compatible A C J)
    (hIJ : I⊆J) : Compatible A C I := fun k hk hsub => hJ k hk (hsub.trans hIJ)

omit [DecidableEq K] in
theorem exactRoster_augmentation (L : Finset E) (A : Finset K) (C : K→Finset E) (k : ℕ) :
    (∑ I∈exactRoster L A C k,(addableSites L A C I).card) =
      (k+1)*(exactRoster L A C (k+1)).card := by
  let F := pairedRoster (exactRoster L A C k) (addableSites L A C)
  let G := pairedRoster (exactRoster L A C (k+1)) id
  let f : Finset E×E→Finset E×E := fun p => (insert p.2 p.1,p.2)
  have hF (p : Finset E×E) (hp : p∈F) :
      p.1⊆L ∧ Compatible A C p.1 ∧ p.1.card=k ∧ p.2∈L ∧ p.2∉p.1 ∧ Compatible A C (insert p.2 p.1) := by
    obtain ⟨hI,h⟩ := (pairedRoster_mem _ _ p).mp hp
    obtain ⟨hs,hC,hc⟩ := (exactRoster_mem _ _ _ _ _).mp hI
    obtain ⟨hl,hCL⟩ := Finset.mem_filter.mp h
    obtain ⟨he,hn⟩ := Finset.mem_sdiff.mp hl
    exact ⟨hs,hC,hc,he,hn,hCL⟩
  have him : F.image f=G := by
    ext p
    constructor
    · intro hp
      obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨hsub,_,hc,he,hn,hC⟩ := hF r hr
      apply (pairedRoster_mem _ _ (f r)).mpr
      exact ⟨(exactRoster_mem _ _ _ _ _).mpr
        ⟨Finset.insert_subset he hsub,hC,by simp [f,Finset.card_insert_of_not_mem hn,hc]⟩,
        Finset.mem_insert_self _ _⟩
    · intro hp
      obtain ⟨hI,he⟩ := (pairedRoster_mem _ _ p).mp hp
      change p.2∈p.1 at he
      obtain ⟨hsub,hC,hc⟩ := (exactRoster_mem _ _ _ _ _).mp hI
      have heq : insert p.2 (p.1.erase p.2)=p.1 := Finset.insert_erase he
      refine Finset.mem_image.mpr ⟨(p.1.erase p.2,p.2),?_,by simp [f,heq]⟩
      apply (pairedRoster_mem _ _ _).mpr
      refine ⟨(exactRoster_mem _ _ _ _ _).mpr ⟨(Finset.erase_subset _ _).trans hsub,
        compatible_mono A C _ _ hC (Finset.erase_subset _ _),?_⟩,?_⟩
      · dsimp
        rw [Finset.card_erase_of_mem he,hc]
        exact Nat.add_sub_cancel _ _
      · exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
          ⟨hsub he,Finset.not_mem_erase _ _⟩,by simpa only [heq] using hC⟩
  have hinj : Set.InjOn f ↑F := by
    intro p hp p' hp' he
    have hy := congrArg Prod.snd he
    have hx := congrArg Prod.fst he
    change p.2=p'.2 at hy
    change insert p.2 p.1=insert p'.2 p'.1 at hx
    obtain ⟨_,_,_,_,hno,_⟩ := hF p hp
    obtain ⟨_,_,_,_,hno',_⟩ := hF p' hp'
    have hn' : p.2∉p'.1 := by simpa only [hy] using hno'
    rw [←hy] at hx
    have her := congrArg (fun I => I.erase p.2) hx
    change (insert p.2 p.1).erase p.2=(insert p.2 p'.1).erase p.2 at her
    have hpEq : p.1=p'.1 := by simpa only [Finset.erase_insert hno,Finset.erase_insert hn'] using her
    exact Prod.ext hpEq hy
  have hcard := Finset.card_image_iff.mpr hinj
  rw [him] at hcard
  unfold F G at hcard
  rw [pairedRoster_card,pairedRoster_card] at hcard
  rw [←hcard]
  have hEq : (∑ I∈exactRoster L A C (k+1),(id I).card) = ∑ _∈exactRoster L A C (k+1),(k+1) :=
    by
      refine Finset.sum_congr rfl fun I hI => ?_
      exact ((exactRoster_mem L A C (k+1) I).mp hI).2.2
  rw [hEq]
  simp [Nat.mul_comm]

end JSP960.BookPrivateCavity.SameM.Reservoir
