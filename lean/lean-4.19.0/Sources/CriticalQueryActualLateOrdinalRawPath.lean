module

public import CriticalQueryActualLateTwoCutTV
public import CriticalQueryActualLateMarkProductTV
@[expose] public section

namespace JSP960.CriticalQuery.Predictable
open Finset FixedSample Poissonization
noncomputable section
variable {C X A : Type*} [Fintype X] [Fintype A] [DecidableEq X] [DecidableEq A]

omit [Fintype X] [Fintype A] [DecidableEq X] [DecidableEq A] in
def frozenSnocReassociate {Y : Type*} (n : ℕ) : (m : ℕ)→Path Y ((1+n)+m)→Path Y (n+m+1)
  | 0,z =>
    let q:=splitFrozenTape 1 n z
    snocMarkPath n q.1 q.2.1
  | m+1,z => (z.1,frozenSnocReassociate n m z.2)

omit [Fintype X] [Fintype A] [DecidableEq X] [DecidableEq A] in
theorem frozen_reassociate_snoc {Y : Type*} (m n : ℕ) (l : Path Y m) (r : Path Y n) (a : Y) :
    frozenSnocReassociate n m (appendFrozenTape (1+n) m l (appendFrozenTape 1 n r (a,PUnit.unit)))=
      snocMarkPath (n+m) (appendFrozenTape n m l r) a := by
  induction m with
  | zero =>
    change snocMarkPath n (splitFrozenTape 1 n (appendFrozenTape 1 n r (a,PUnit.unit))).1
      (splitFrozenTape 1 n (appendFrozenTape 1 n r (a,PUnit.unit))).2.1=_
    have h := (frozenTapeAppendEquiv 1 n (X:=Y)).left_inv (r,(a,PUnit.unit))
    change splitFrozenTape 1 n (appendFrozenTape 1 n r (a,PUnit.unit))=(r,(a,PUnit.unit)) at h
    rw [h]
    rfl
  | succ m ih =>
    change (l.1,frozenSnocReassociate n m (appendFrozenTape (1+n) m l.2 (appendFrozenTape 1 n r (a,PUnit.unit))))=
      (l.1,snocMarkPath (n+m) (appendFrozenTape n m l.2 r) a)
    rw [ih]

omit [Fintype A] [DecidableEq X] [DecidableEq A] in
theorem fixed_count_snoc_atom (M : List (C×X)→C→FiniteLaw X)
    (n : ℕ) (h : List (C×X)) (c : Path C n) (z : Path X n) (a : C) (x : X) :
    (fixedCountExplicitUpdates M (n+1) h (snocMarkPath n c a)).mass (snocMarkPath n z x)=
      (fixedCountExplicitUpdates M n h c).mass z *
        (M (finalHistory n h (zipCountLabels n c z)) a).mass x := by
  induction n generalizing h with
  | zero =>
    cases c
    cases z
    simp [snocMarkPath,fixedCountExplicitUpdates,nilLaw,finalHistory,join]
  | succ n ih =>
    change (M h c.1).mass z.1*(fixedCountExplicitUpdates M (n+1) ((c.1,z.1)::h)
        (snocMarkPath n c.2 a)).mass (snocMarkPath n z.2 x)=
      ((M h c.1).mass z.1*(fixedCountExplicitUpdates M n ((c.1,z.1)::h) c.2).mass z.2)*
      (M (finalHistory n ((c.1,z.1)::h) (zipCountLabels n c.2 z.2)) a).mass x
    rw [ih,mul_assoc]

omit [Fintype X] [Fintype A] [DecidableEq X] [DecidableEq A] in
def takeSnocTape {Y : Type*} : (n : ℕ)→Path Y (n+1)→Path Y n
  | 0,_ => PUnit.unit
  | n+1,z => (z.1,takeSnocTape n z.2)

omit [Fintype X] [Fintype A] [DecidableEq X] [DecidableEq A] in
def lastSnocTape {Y : Type*} : (n : ℕ)→Path Y (n+1)→Y
  | 0,z => z.1
  | n+1,z => lastSnocTape n z.2

omit [Fintype X] [Fintype A] [DecidableEq X] [DecidableEq A] in
theorem frozen_take_snoc {Y : Type*} (n : ℕ) (x : Y) (w : Path Y n) :
    takeSnocTape n (snocMarkPath n w x)=w := by
  induction n with
  | zero => cases w; rfl
  | succ n ih =>
    change (w.1,takeSnocTape n (snocMarkPath n w.2 x))=w
    rw [ih]
    cases w
    rfl

omit [Fintype X] [Fintype A] [DecidableEq X] [DecidableEq A] in
theorem frozen_last_snoc {Y : Type*} (n : ℕ) (x : Y) (w : Path Y n) :
    lastSnocTape n (snocMarkPath n w x)=x := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih w.2

omit [Fintype X] [Fintype A] [DecidableEq X] [DecidableEq A] in
theorem frozen_snoc_take_last {Y : Type*} (n : ℕ) (z : Path Y (n+1)) :
    snocMarkPath n (takeSnocTape n z) (lastSnocTape n z)=z := by
  induction n with
  | zero => rcases z with ⟨a,b⟩; cases b; rfl
  | succ n ih =>
    change (z.1,snocMarkPath n (takeSnocTape n z.2) (lastSnocTape n z.2))=z
    rw [ih]
    cases z
    rfl

omit [Fintype X] [Fintype A] [DecidableEq X] [DecidableEq A] in
def frozenOneSnocEquiv {Y : Type*} (n : ℕ) : Path Y n×Path Y 1≃Path Y (n+1) where
  toFun z := snocMarkPath n z.1 z.2.1
  invFun z := (takeSnocTape n z,(lastSnocTape n z,PUnit.unit))
  left_inv := by
    rintro ⟨w,x,u⟩
    cases u
    simp only [frozen_take_snoc,frozen_last_snoc]
  right_inv := frozen_snoc_take_last n

omit [Fintype A] [DecidableEq A] in
theorem fixed_count_snoc_reassociated_law (M : List (C×X)→C→FiniteLaw X)
    (m n : ℕ) (h : List (C×X)) (pre : Path C m) (near : Path C n) (c : C) :
    mapLaw (fixedCountExplicitUpdates M ((1+n)+m) h
      (appendFrozenTape (1+n) m pre (appendFrozenTape 1 n near (c,PUnit.unit))))
      (frozenSnocReassociate n m)=
    fixedCountExplicitUpdates M (n+m+1) h (snocMarkPath (n+m) (appendFrozenTape n m pre near) c) := by
  induction m generalizing h with
  | zero =>
    apply finite_law_eq_of_path_means
    intro f
    rw [pathMean_mapLaw]
    unfold pathMean
    let e : Path X n×Path X 1≃Path X (1+n) := frozenTapeAppendEquiv 1 n
    let es : Path X n×Path X 1≃Path X (n+1) := frozenOneSnocEquiv n
    let G := fun w : Path X (1+n) =>
      (fixedCountExplicitUpdates M (1+n) h (appendFrozenTape 1 n near (c,PUnit.unit))).mass w*
        f (frozenSnocReassociate n 0 w)
    let J := fun w : Path X (n+1)=>
      (fixedCountExplicitUpdates M (n+1) h (snocMarkPath n near c)).mass w*f w
    change (∑ x,G x)=∑ x,J x
    calc
      _=∑ z,G (e z) := (Fintype.sum_equiv e (fun z=>G (e z)) G (fun _=>rfl)).symm
      _=∑ z,J (es z) := ?_
      _=_ := Fintype.sum_equiv es (fun z=>J (es z)) J (fun _=>rfl)
    apply sum_congr rfl
    intro z _
    obtain ⟨v,a,u⟩:=z
    cases u
    change (fixedCountExplicitUpdates M (1+n) h (appendFrozenTape 1 n near (c,PUnit.unit))).mass
        (appendFrozenTape 1 n v (a,PUnit.unit))*
          f (frozenSnocReassociate n 0 (appendFrozenTape 1 n v (a,PUnit.unit))) =
        (fixedCountExplicitUpdates M (n+1) h (snocMarkPath n near c)).mass (snocMarkPath n v a)*
          f (snocMarkPath n v a)
    have hS := frozen_reassociate_snoc 0 n PUnit.unit v a
    change frozenSnocReassociate n 0 (appendFrozenTape 1 n v (a,PUnit.unit))=snocMarkPath n v a at hS
    erw [hS, fixed_count_append_frozen_atoms]
    have hz : (fixedCountExplicitUpdates M 1 (finalHistory n h (zipCountLabels n near v)) (c,PUnit.unit)).mass
        (a,PUnit.unit)=(M (finalHistory n h (zipCountLabels n near v)) c).mass a := by
      change _*1=_
      rw [mul_one]
    erw [hz,fixed_count_snoc_atom]
  | succ m ih =>
    apply finite_law_eq_of_path_means
    intro f
    rw [pathMean_mapLaw]
    let P := M h pre.1
    let Q := fun x=>fixedCountExplicitUpdates M ((1+n)+m) ((pre.1,x)::h)
      (appendFrozenTape (1+n) m pre.2 (appendFrozenTape 1 n near (c,PUnit.unit)))
    let H := fun x=>fixedCountExplicitUpdates M (n+m+1) ((pre.1,x)::h)
      (snocMarkPath (n+m) (appendFrozenTape n m pre.2 near) c)
    change pathMean (join P Q) (fun z=>f (z.1,frozenSnocReassociate n m z.2))=pathMean (join P H) f
    erw [pathMean_join_exact,pathMean_join_exact]
    apply sum_congr rfl
    intro z _
    congr 1
    change pathMean (Q z) ((fun a=>f (z,a)) ∘ frozenSnocReassociate n m)=pathMean (H z) (fun a=>f (z,a))
    rw [←pathMean_mapLaw,ih]
    rfl

omit [Fintype X] [Fintype A] [DecidableEq X] [DecidableEq A] in
theorem frozen_readout_snoc_from_two_cut (m n : ℕ) (z : Path (X×Option A) ((1+n)+m)) :
    snocMarkPath (n+m) (frozenRawTwoCutView m n z).1 (frozenRawTwoCutView m n z).2=
      mapPath Prod.snd (n+m+1) (frozenSnocReassociate n m z) := by
  let e : Path (X×Option A) m×Path (X×Option A) (1+n) ≃ Path (X×Option A) ((1+n)+m) :=
    frozenTapeAppendEquiv (1+n) m
  let q : Path (X×Option A) n×Path (X×Option A) 1 ≃ Path (X×Option A) (1+n) :=
    frozenTapeAppendEquiv 1 n
  obtain ⟨⟨l,b⟩,rfl⟩ := e.surjective z
  obtain ⟨⟨r,a,u⟩,rfl⟩ := q.surjective b
  cases u
  have he := e.left_inv (l,q (r,(a,PUnit.unit)))
  have hq := q.left_inv (r,(a,PUnit.unit))
  change splitFrozenTape (1+n) m (e (l,q (r,(a,PUnit.unit))))=(l,q (r,(a,PUnit.unit))) at he
  change splitFrozenTape 1 n (q (r,(a,PUnit.unit)))=(r,(a,PUnit.unit)) at hq
  unfold frozenRawTwoCutView
  rw [he]
  dsimp only
  rw [hq]
  change snocMarkPath (n+m) (appendFrozenTape n m (mapPath Prod.snd m l) (mapPath Prod.snd n r)) a.2=
    mapPath Prod.snd (n+m+1) (frozenSnocReassociate n m
      (appendFrozenTape (1+n) m l (appendFrozenTape 1 n r (a,PUnit.unit))))
  rw [frozen_reassociate_snoc]
  have map_snoc : ∀ (k : ℕ) (w : Path (X×Option A) k),
      mapPath Prod.snd (k+1) (snocMarkPath k w a)=snocMarkPath k (mapPath Prod.snd k w) a.2 := by
    intro k
    induction k with
    | zero => intro w; rfl
    | succ k ih =>
      intro w
      change (w.1.2,mapPath Prod.snd (k+1) (snocMarkPath k w.2 a)) =
        (w.1.2,snocMarkPath k (mapPath Prod.snd k w.2) a.2)
      rw [ih]
  rw [map_snoc,map_path_append_frozen_tape]

#print axioms fixed_count_snoc_reassociated_law
end
end JSP960.CriticalQuery.Predictable

