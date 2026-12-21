module

public import Response.ERLower.BlankSew
public import Response.SATGraph.Outward
@[expose] public section

/-! A pinned hole is removed exactly, not paid by dividing an
unconditional small error by the probability of being a hole. -/
open Fintype Finset Equiv Sum Real Response.ER Response.ER.Probe
open scoped Classical
noncomputable section
namespace Response.ERLower
open Response.SATGraph Pairing
variable {A S I : Type} {rev : A → A} {w : S → A} {v : I → A}

def appendHoles (P : Pairing rev w) (v : I → A) : Pairing rev (Sum.elim w v) where
  adj x y := match x,y with
    | inl x,inl y => P.adj x y
    | _,_ => False
  symm := by
    intro x y h
    cases x <;> cases y <;> first | exact P.symm h | exact False.elim h
  loopless := by
    intro x h
    cases x <;> first | exact P.loopless _ h | exact h
  unique := by
    intro x y z h h'
    cases x <;> cases y <;> cases z <;>
      first | exact congrArg Sum.inl (P.unique h h') | exact False.elim h | exact False.elim h'
  typed := by
    intro x y h
    cases x <;> cases y <;> first | exact P.typed h | exact False.elim h

theorem appendHoles_cut (P : Pairing rev w) (v : I → A) :
    (appendHoles P v).cut=P := by apply Pairing.ext; intros; rfl

theorem appended_hole (P : Pairing rev w) (v : I → A) (i : I) :
    (appendHoles P v).Hole (inr i) := by rintro (y|y) <;> exact id

theorem appendHoles_of_cut (P : Pairing rev (Sum.elim w v)) (h : ∀ i : I,P.Hole (inr i)) :
    appendHoles P.cut v=P := by
  apply Pairing.ext
  rintro (x|x) (y|y)
  · rfl
  · exact iff_of_false id (fun ht => h y _ (P.symm ht))
  · exact iff_of_false id (h x _)
  · exact iff_of_false id (h x _)

theorem kept_hole_iff (P : Pairing rev w) (v : I → A) (s : S) :
    (appendHoles P v).Hole (inl s) ↔ P.Hole s := by
  constructor
  · intro h y; exact h (inl y)
  · rintro h (y|y); exact h y; exact id

def appendedSupply (P : Pairing rev w) (v : I → A) (a : A) :
    P.Supply a ⊕ {i : I // v i=a} ≃ (appendHoles P v).Supply a where
  toFun x := match x with
    | inl x => ⟨inl x.val,x.property.1,(kept_hole_iff P v _).mpr x.property.2⟩
    | inr y => ⟨inr y.val,y.property,appended_hole P v _⟩
  invFun x := match x with
    | ⟨inl y,hy,hh⟩ => inl ⟨y,hy,(kept_hole_iff P v _).mp hh⟩
    | ⟨inr y,hy,_⟩ => inr ⟨y,hy⟩
  left_inv := by rintro (x|y) <;> rfl
  right_inv := by rintro ⟨x|x,_,_⟩ <;> rfl

variable [Fintype S] [Fintype I]

def pinnedStock (k : A → ℕ) (v : I → A) (a : A) := k a+card {i // v i=a}

theorem appendedStock (P : Pairing rev w) (v : I → A) :
    (appendHoles P v).stock=pinnedStock P.stock v := by
  funext a
  unfold pinnedStock Pairing.stock
  rw [← Fintype.card_congr (appendedSupply P v a),Fintype.card_sum]

abbrev PinnedPool (rev : A → A) (w : S → A) (v : I → A) (k : A → ℕ) :=
  {P : Pairing.Pool rev (Sum.elim w v) (pinnedStock k v) // ∀ i : I,P.val.Hole (inr i)}

instance pinnedPoolFintype (k : A → ℕ) : Fintype (PinnedPool rev w v k) := Fintype.ofFinite _

def deletePinned (k : A → ℕ) : PinnedPool rev w v k ≃ Pairing.Pool rev w k where
  toFun P := ⟨P.val.val.cut,by
    have H := P.val.property
    rw [← appendHoles_of_cut P.val.val P.property,appendedStock] at H
    funext s
    exact Nat.add_right_cancel (congrFun H s)⟩
  invFun P := ⟨⟨appendHoles P.val v,by rw [appendedStock,P.property]⟩,
    appended_hole P.val v⟩
  left_inv P := Subtype.ext (Subtype.ext (appendHoles_of_cut P.val.val P.property))
  right_inv P := Subtype.ext (appendHoles_cut P.val v)

theorem avg_given_physical_holes {k : A → ℕ} [Nonempty (Pairing.Pool rev w k)]
    (f : Pairing.Pool rev w k → ℝ) :
    letI : Nonempty (PinnedPool rev w v k) := ⟨(deletePinned k).symm (Classical.choice inferInstance)⟩
    avg (uniform (PinnedPool rev w v k)) (fun P => f (deletePinned k P)) =
      avg (uniform (Pairing.Pool rev w k)) f := by
  let E : PinnedPool rev w v k ≃ Pairing.Pool rev w k := deletePinned k
  unfold avg
  simp only [Probe.uniform,card_congr E]
  exact Equiv.sum_comp E (fun P => (card (Pairing.Pool rev w k):ℝ)⁻¹*f P)

theorem outward_after_pins [Fintype A] {k : A → ℕ} [Nonempty (Pairing.Pool rev w k)]
    (hr : Function.Involutive rev) (U : Finset S) {r : ℝ}
    (hs : ∀ i∈U,(k (w i):ℝ)+U.card≤card {j // w j=w i}*r) :
    letI : Nonempty (PinnedPool rev w v k) := ⟨(deletePinned k).symm (Classical.choice inferInstance)⟩
    avg (uniform (PinnedPool rev w v k)) (fun P => if outward U P.val.val.cut then (0:ℝ) else 1)≤U.card*r := by
  let _ : Nonempty (PinnedPool rev w v k) := ⟨(deletePinned k).symm (Classical.choice inferInstance)⟩
  have h := avg_given_physical_holes (rev:=rev) (w:=w) (v:=v) (k:=k) (fun P => if outward U P.val then (0:ℝ) else 1)
  change avg (uniform (PinnedPool rev w v k)) (fun P => if outward U P.val.val.cut then (0:ℝ) else 1) = _ at h
  rw [h]
  convert outward_error (rev:=rev) (w:=w) (k:=k) hr U hs using 2
  congr


section HoleSampling

variable [Fintype A] {k : A → ℕ} [Nonempty (Pairing.Pool rev w k)]

omit [Fintype S] [Fintype A] in
private theorem relabel_hole (P : Pairing rev w) (g : Shuffle w) (i : S) :
    (P.relabel g).Hole (g.val i) ↔ P.Hole i := by
  constructor
  · intro h j hj
    exact h _ ((P.relabel_adj g i j).mpr hj)
  · intro h j hj
    obtain ⟨y,rfl⟩ := g.val.surjective j
    exact h _ ((P.relabel_adj g i y).mp hj)

omit [Fintype A] in
private theorem holes_in_colour (P : Pairing rev w) (a : A) :
    (∑ j : {i : S // w i=a},if P.Hole j.val then (1:ℝ) else 0)=(P.stock a:ℝ) := by
  classical
  let T := (univ : Finset {i : S // w i=a}).filter (fun j => P.Hole j.val)
  let E : ↥T ≃ P.Supply a :=
    { toFun j := ⟨j.val.val,j.val.property,(mem_filter.mp j.property).2⟩
      invFun j := ⟨⟨j.val,j.property.1⟩,mem_filter.mpr ⟨mem_univ _,j.property.2⟩⟩
      left_inv j := rfl
      right_inv j := rfl }
  have he : T.card=P.stock a := by
    unfold Pairing.stock
    exact (Fintype.card_coe T).symm.trans (Fintype.card_congr E)
  simp only [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  change (T.card:ℝ)=(P.stock a:ℝ)
  rw [he]

/-- The event that the nominated physical slot is a hole has its true
exchangeable inventory probability, not a union-bound approximation. -/
theorem one_hole_probability (hr : Function.Involutive rev) (i : S) :
    avg (uniform (Pool rev w k)) (fun P => if P.val.Hole i then (1:ℝ) else 0) =
      (k (w i):ℝ)/card {j : S // w j=w i} := by
  let q := uniform (Pool rev w k)
  let F (s : S) (P : Pool rev w k) : ℝ := if P.val.Hole s then 1 else 0
  have hE (j : {s : S // w s=w i}) : avg q (F j.val)=avg q (F i) := by
    let g := Response.SATGraph.Shuffle.exchange j.property
    let e := (Pairing.orbit (k:=k) hr).act g
    have he (P : Pool rev w k) : F i (e P)=F j.val P := by
      have hg : g.val j.val=i := Equiv.swap_apply_left _ _
      unfold F
      change (if (P.val.relabel g).Hole i then (1:ℝ) else 0) = _
      have hEq := relabel_hole P.val g j.val
      rw [hg] at hEq
      simp only [hEq]
    unfold avg
    exact Fintype.sum_equiv e _ _ (fun P => by simp only [q,Probe.uniform,he])
  have hs : (∑ j : {s : S // w s=w i},avg q (F j.val))=k (w i) := by
    rw [← Probe.avg_sum]
    have he (P : Pool rev w k) : (∑ j : {s : S // w s=w i},F j.val P)=(k (w i):ℝ) := by
      unfold F
      rw [holes_in_colour,P.property]
    change avg q (fun P => ∑ j : {s : S // w s=w i},F j.val P) = _
    exact (congrArg (avg q) (funext he)).trans (avg_const q _)
  simp only [hE,sum_const,card_univ,nsmul_eq_mul] at hs
  have hP : (0:ℝ)<card {s : S // w s=w i} :=
    by exact_mod_cast (Fintype.card_pos_iff.mpr (show Nonempty {s : S // w s=w i} from ⟨⟨i,rfl⟩⟩))
  change avg q (F i) = _
  apply (eq_div_iff hP.ne').mpr
  simpa only [mul_comm] using hs

end HoleSampling

variable {J : Type} [Fintype J] [Fintype A] {u : J → A}

abbrev PinnedExternal (rev : A → A) (w : S → A) (u : J → A) (v : I → A) (k : A → ℕ) :=
  {P : PinnedPool rev (Sum.elim w u) v k // P.val.val.cut.External}

def removePinnedExternal (k : A → ℕ) :
    PinnedExternal rev w u v k ≃ Pairing.After rev w u k where
  toFun P := ⟨P.val.val.val.cut,P.property,(deletePinned k P.val).property⟩
  invFun P := ⟨(deletePinned k).symm ⟨P.val,P.property.2⟩,P.property.1⟩
  left_inv P := Subtype.ext ((deletePinned k).left_inv P.val)
  right_inv _ := rfl

omit [Fintype A] in
theorem nonemptyPinnedExternal (hr : Function.Involutive rev) (k : A → ℕ)
    [Nonempty (Pool rev w (fun a => demand rev u a+k a))] :
    Nonempty (PinnedExternal rev w u v k) := by
  let P : Pool rev w (fun a => demand rev u a+k a) := Classical.choice inferInstance
  exact ⟨(removePinnedExternal k).symm (poolEquiv hr w u k ⟨P,Classical.choice inferInstance⟩)⟩

/-- At fixed words and final stock, conditional on the marked ports
being holes and all other new ports going outward, delete the whole
packet. The old matching is uniform at its corrected stock and its
reattachment is a genuine uniform compatible injection. -/
theorem actual_packet_deletion (hr : Function.Involutive rev) (k : A → ℕ)
    [Nonempty (Pool rev w (fun a => demand rev u a+k a))]
    (f : Pairing.After rev w u k → ℝ) :
    letI := nonemptyPinnedExternal (w:=w) (u:=u) (v:=v) hr k
    avg (uniform (PinnedExternal rev w u v k)) (fun P => f (removePinnedExternal k P)) =
      avg (uniform (Pool rev w (fun a => demand rev u a+k a))) (fun P =>
        avg (uniform (Attachment P.val u)) (fun c => f (poolEquiv hr w u k ⟨P,c⟩))) := by
  let E : PinnedExternal rev w u v k ≃ Pairing.After rev w u k := removePinnedExternal k
  let _ : Nonempty (PinnedExternal rev w u v k) := nonemptyPinnedExternal (w:=w) (u:=u) (v:=v) hr k
  let _ : Nonempty (Pairing.After rev w u k) := ⟨E (Classical.choice inferInstance)⟩
  have h : avg (uniform (PinnedExternal rev w u v k)) (fun P => f (E P)) =
    avg (uniform (Pairing.After rev w u k)) f := by
    unfold avg
    simp only [uniform,card_congr E]
    exact Equiv.sum_comp E (fun P => (card (Pairing.After rev w u k):ℝ)⁻¹*f P)
  exact h.trans (uniform_external hr f)

end Response.ERLower

#print axioms Response.ERLower.avg_given_physical_holes
#print axioms Response.ERLower.outward_after_pins
#print axioms Response.ERLower.actual_packet_deletion
#print axioms Response.ERLower.one_hole_probability
