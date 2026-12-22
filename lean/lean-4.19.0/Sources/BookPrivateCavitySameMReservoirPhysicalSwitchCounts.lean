module

public import BookPrivateCavitySameMReservoirPhysicalSwitch
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM.Reservoir
open Classical
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def physicalPairRoster (flagA flagB : Bool) (P Q : Finset V) : Finset (Option V × Option V) :=
  (((if flagA then P.image some else {none}) : Finset (Option V)) ×ˢ
   ((if flagB then Q.image some else {none}) : Finset (Option V))).filter
    (fun pq => pq.1=none ∨ pq.2=none ∨ pq.1≠pq.2)

omit [Fintype V] in
theorem physicalPairRoster_card_lower (flagA flagB : Bool) (P Q : Finset V) (r : ℕ)
    (hP : r+1≤P.card) (hQ : r+1≤Q.card) :
    r^((if flagA then 1 else 0)+(if flagB then 1 else 0))≤(physicalPairRoster flagA flagB P Q).card := by
  cases flagA <;> cases flagB
  · simp only [Bool.false_eq_true,ite_false,zero_add,pow_zero]
    exact Nat.succ_le_of_lt
      (Finset.card_pos.mpr ⟨((none : Option V),none), by simp [physicalPairRoster]⟩ :
        0<(physicalPairRoster false false P Q).card)
  · have h : Q.image (fun z => ((none : Option V),some z)) ⊆ physicalPairRoster false true P Q := by
      intro e he
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp he
      simp [physicalPairRoster,hz]
    have hc := Finset.card_image_of_injective (f:=fun z => ((none : Option V),some z)) Q (fun x y h => Option.some.inj (congrArg Prod.snd h))
    simp only [Bool.false_eq_true,ite_false,ite_true,zero_add,pow_one]
    exact (Nat.le_of_lt (Nat.lt_of_succ_le hQ)).trans (hc.ge.trans (Finset.card_le_card h))
  · have h : P.image (fun z => (some z,(none : Option V))) ⊆ physicalPairRoster true false P Q := by
      intro e he
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp he
      simp [physicalPairRoster,hz]
    have hc := Finset.card_image_of_injective (f:=fun z => (some z,(none : Option V))) P (fun x y h => Option.some.inj (congrArg Prod.fst h))
    simp only [Bool.false_eq_true,ite_false,ite_true,add_zero,pow_one]
    exact (Nat.le_of_lt (Nat.lt_of_succ_le hP)).trans (hc.ge.trans (Finset.card_le_card h))
  · let B := (P×ˢQ).filter (fun pq => pq.1≠pq.2)
    let f (xy : V×V) := (some xy.1,some xy.2)
    have h : B.image f ⊆ physicalPairRoster true true P Q := by
      intro e he
      obtain ⟨⟨x,y⟩,hxy,rfl⟩ := Finset.mem_image.mp he
      obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hxy
      obtain ⟨hx,hy⟩ := Finset.mem_product.mp h1
      simp [f,physicalPairRoster,hx,hy,h2]
    have hi : Function.Injective f := fun a b he =>
      Prod.ext (Option.some.inj (congrArg Prod.fst he)) (Option.some.inj (congrArg Prod.snd he))
    have hb := JSP960.BookPrivateCavity.SameM.placebo_two_count P Q r r (Nat.le_of_lt (Nat.lt_of_succ_le hP)) hQ
    have hh := (Finset.card_image_of_injective B hi).ge.trans (Finset.card_le_card h)
    simpa only [Bool.true_eq,ite_true,show (1+1:ℕ)=2 by norm_num,pow_two] using hb.trans hh

theorem rowSwitchPairs_card_lower (F : Finset (Sym2 V)) (uv : Bool) (J X : RowState V) (r : ℕ)
    (h₁ : r+1≤(JSP960.BookPrivateCavity.SameM.placeboOpts (frozenNeighborhood F)
      X.1 (if uv then X.2 else ∅) J.1).card)
    (h₂ : r+1≤(JSP960.BookPrivateCavity.SameM.placeboOpts (frozenNeighborhood F)
      X.2 (if uv then X.1 else ∅) J.2).card) :
    r^rowSwitchAdded J ≤ (rowSwitchPairs F uv J X).card := by
  let P := JSP960.BookPrivateCavity.SameM.placeboOpts (frozenNeighborhood F) X.1 (if uv then X.2 else ∅) J.1
  let Q := JSP960.BookPrivateCavity.SameM.placeboOpts (frozenNeighborhood F) X.2 (if uv then X.1 else ∅) J.2
  have h := physicalPairRoster_card_lower (decide (J.1.card%2=1)) (decide (J.2.card%2=1)) P Q r h₁ h₂
  have hWord : (if decide (J.1.card%2=1) then 1 else 0)+(if decide (J.2.card%2=1) then 1 else 0)=rowSwitchAdded J := by
    simp only [decide_eq_true_eq,rowSwitchAdded]
    split <;> split <;> omega
  rw [hWord] at h
  simpa only [physicalPairRoster,decide_eq_true_eq,rowSwitchPairs,rowSwitchOpts,P,Q] using h

omit [Fintype V] in
theorem addPlacebo_mem_orig_or (p : Option V) (I J : Finset V) (x : V) (h : x∈addPlacebo p (I\J)) :
    x∈I ∨ p=some x := by
  cases p with
  | none => exact Or.inl (Finset.mem_sdiff.mp h).1
  | some z =>
    rcases Finset.mem_insert.mp h with he|he
    · exact Or.inr (congrArg some he.symm)
    · exact Or.inl (Finset.mem_sdiff.mp he).1

omit [Fintype V] in
theorem addPlacebo_injective_of_fresh (I J : Finset V) (p q : Option V)
    (hp : ∀x,p=some x→x∉I) (hq : ∀x,q=some x→x∉I) :
    addPlacebo p (I\J)=addPlacebo q (I\J) → p=q := by
  intro h
  cases p with
  | none =>
    cases q with
    | none => rfl
    | some z =>
      have hZ : z∈addPlacebo (some z) (I\J) := Finset.mem_insert_self _ _
      rw [←h] at hZ
      exact (hq z rfl (Finset.mem_sdiff.mp hZ).1).elim
  | some z =>
    have hZ : z∈addPlacebo (some z) (I\J) := Finset.mem_insert_self _ _
    rw [h] at hZ
    exact ((addPlacebo_mem_orig_or q I J z hZ).resolve_left (hp z rfl)).symm

theorem rowSwitchOutput_inj (F : Finset (Sym2 V)) (uv : Bool) (J X : RowState V) :
    Set.InjOn (rowSwitchOutput J X) ↑(rowSwitchPairs F uv J X) := by
  intro p hp q hq hEq
  have hFresh (p : Option V × Option V) (hp : p∈rowSwitchPairs F uv J X) :
      (∀x,p.1=some x→x∉X.1) ∧ ∀x,p.2=some x→x∉X.2 := by
    obtain ⟨hp₁,hp₂⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
    exact ⟨fun x hx => ((rowSwitchOpts_card_presence F uv J.1 X.1 X.2 p.1 hp₁).2 x hx).1,
           fun x hx => ((rowSwitchOpts_card_presence F uv J.2 X.2 X.1 p.2 hp₂).2 x hx).1⟩
  have hp' := hFresh p hp
  have hq' := hFresh q hq
  exact Prod.ext (addPlacebo_injective_of_fresh X.1 J.1 p.1 q.1 hp'.1 hq'.1 (congrArg Prod.fst hEq))
    (addPlacebo_injective_of_fresh X.2 J.2 p.2 q.2 hp'.2 hq'.2 (congrArg Prod.snd hEq))

noncomputable def actualRowSwitchRel (F : Finset (Sym2 V)) (uv : Bool) (J : RowState V)
    (X Y : RowState V) : Bool :=
  decide (∃ pq∈rowSwitchPairs F uv J X,rowSwitchOutput J X pq=Y)

theorem actualRowSwitchRel_iff (F : Finset (Sym2 V)) (uv : Bool) (J X Y : RowState V) :
    actualRowSwitchRel F uv J X Y=true ↔ ∃ pq∈rowSwitchPairs F uv J X,rowSwitchOutput J X pq=Y := by
  simp [actualRowSwitchRel]

theorem actualRowSwitch_forward (F : Finset (Sym2 V)) (uv : Bool) (J X : RowState V)
    (All : Finset (RowState V)) (r : ℕ)
    (h₁ : r+1≤(JSP960.BookPrivateCavity.SameM.placeboOpts (frozenNeighborhood F)
      X.1 (if uv then X.2 else ∅) J.1).card)
    (h₂ : r+1≤(JSP960.BookPrivateCavity.SameM.placeboOpts (frozenNeighborhood F)
      X.2 (if uv then X.1 else ∅) J.2).card)
    (hClosed : ∀ pq∈rowSwitchPairs F uv J X,rowSwitchOutput J X pq∈All) :
    r^rowSwitchAdded J ≤ (All.filter (actualRowSwitchRel F uv J X · = true)).card := by
  have h := rowSwitchPairs_card_lower F uv J X r h₁ h₂
  have hi := Finset.card_image_of_injOn (rowSwitchOutput_inj F uv J X)
  have hSub : (rowSwitchPairs F uv J X).image (rowSwitchOutput J X)⊆
      All.filter (actualRowSwitchRel F uv J X · = true) := by
    intro Y hY
    obtain ⟨pq,hM,rfl⟩ := Finset.mem_image.mp hY
    exact Finset.mem_filter.mpr ⟨hClosed pq hM,(actualRowSwitchRel_iff F uv J X _).mpr ⟨pq,hM,rfl⟩⟩
  exact h.trans (hi.ge.trans (Finset.card_le_card hSub))

noncomputable def inverseOptions (j : ℕ) (Y : Finset V) : Finset (Option V) :=
  if j%2=1 then Y.image some else {none}

def recoverRow (J Y : Finset V) (p : Option V) : Finset V :=
  (p.elim Y (fun z=>Y.erase z)) ∪ J

omit [Fintype V] in
theorem recoverRow_after_switch (I J : Finset V) (p : Option V) (hJ : J⊆I)
    (hp : ∀ z,p=some z→z∉I) :
    recoverRow J (addPlacebo p (I\J)) p=I := by
  cases p with
  | none => exact Finset.sdiff_union_of_subset hJ
  | some z => exact JSP960.BookPrivateCavity.SameM.recover_pinned_row I J z hJ (hp z rfl)

omit [Fintype V] in
theorem inverseOptions_mem (I J : Finset V) (p : Option V) (h : placeboPresent p=J.card%2) :
    p∈inverseOptions J.card (addPlacebo p (I\J)) := by
  cases p with
  | none =>
    change 0=J.card%2 at h
    simp [inverseOptions,←h]
  | some z =>
    change 1=J.card%2 at h
    rw [inverseOptions,ite_eq_left h.symm]
    exact Finset.mem_image.mpr ⟨z,Finset.mem_insert_self _ _,rfl⟩

omit [Fintype V] in
theorem inverseOptions_card (J Y : Finset V) :
    (inverseOptions J.card Y).card=Y.card^(J.card%2) := by
  by_cases h : J.card%2=1
  · rw [inverseOptions,ite_eq_left h,Finset.card_image_of_injective _ (Option.some_injective _),h,pow_one]
  · have h0 : J.card%2=0 := by omega
    rw [inverseOptions,ite_eq_right h,h0,pow_zero,Finset.card_singleton]

theorem actualRowSwitch_reverse (F : Finset (Sym2 V)) (uv : Bool) (J Y : RowState V)
    (Bad : Finset (RowState V)) (d : ℕ)
    (hY₁ : Y.1.card≤d) (hY₂ : Y.2.card≤d)
    (hPins : ∀ X∈Bad,J.1⊆X.1 ∧ J.2⊆X.2) :
    (Bad.filter (actualRowSwitchRel F uv J · Y = true)).card≤d^rowSwitchAdded J := by
  let Src := Bad.filter (actualRowSwitchRel F uv J · Y = true)
  let Targets := inverseOptions J.1.card Y.1 ×ˢ inverseOptions J.2.card Y.2
  have hW (X : Src) : ∃ pq∈rowSwitchPairs F uv J X.1,rowSwitchOutput J X.1 pq=Y :=
    (actualRowSwitchRel_iff F uv J X.1 Y).mp (Finset.mem_filter.mp X.2).2
  let pick (X : Src) := Classical.choose (hW X)
  have hPick (X : Src) : pick X∈rowSwitchPairs F uv J X.1 ∧ rowSwitchOutput J X.1 (pick X)=Y :=
    Classical.choose_spec (hW X)
  have hRecovery (X : Src) :
      (recoverRow J.1 Y.1 (pick X).1,recoverRow J.2 Y.2 (pick X).2)=X.1 := by
    have hm := Finset.mem_product.mp (Finset.mem_filter.mp (hPick X).1).1
    have h1 := (rowSwitchOpts_card_presence F uv J.1 X.1.1 X.1.2 (pick X).1 hm.1).2
    have h2 := (rowSwitchOpts_card_presence F uv J.2 X.1.2 X.1.1 (pick X).2 hm.2).2
    have hJ := hPins X.1 (Finset.mem_filter.mp X.2).1
    rw [←(hPick X).2]
    exact Prod.ext (recoverRow_after_switch X.1.1 J.1 (pick X).1 hJ.1 (fun z hz=>(h1 z hz).1))
      (recoverRow_after_switch X.1.2 J.2 (pick X).2 hJ.2 (fun z hz=>(h2 z hz).1))
  let map (X : Src) : Targets := by
    refine ⟨pick X,?_⟩
    have hm := Finset.mem_product.mp (Finset.mem_filter.mp (hPick X).1).1
    have h1 := (rowSwitchOpts_card_presence F uv J.1 X.1.1 X.1.2 (pick X).1 hm.1).1
    have h2 := (rowSwitchOpts_card_presence F uv J.2 X.1.2 X.1.1 (pick X).2 hm.2).1
    have h := (hPick X).2
    dsimp [Targets]
    rw [←h]
    exact Finset.mem_product.mpr
      ⟨inverseOptions_mem X.1.1 J.1 (pick X).1 h1,inverseOptions_mem X.1.2 J.2 (pick X).2 h2⟩
  have hinj : Function.Injective map := by
    intro X W hh
    have he : pick X=pick W := congrArg Subtype.val hh
    apply Subtype.ext
    rw [←hRecovery X,←hRecovery W,he]
  have hCard := Fintype.card_le_of_injective map hinj
  simp only [Fintype.card_coe] at hCard
  apply hCard.trans
  unfold Targets rowSwitchAdded
  rw [Finset.card_product,inverseOptions_card,inverseOptions_card,pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hY₁ _) (Nat.pow_le_pow_left hY₂ _)

end JSP960.BookPrivateCavity.SameM.Reservoir

