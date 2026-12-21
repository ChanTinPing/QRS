module

public import Response.SATGraph.Completion
@[expose] public section

/-!
# Exact colour-reservoir reveal

When the selected word labels fix the present left and available right
sockets of a single colour, the actual draw is an injection. Revealing
one partner yields a uniform target and a new uniform injection on the
remaining sockets, exactly. There is no consistency assumption on
previously revealed words here; those words may be used to choose the
next colour and left socket before applying this one-step identity.
-/
noncomputable section
open scoped Classical BigOperators
namespace Response.SATModel.EnergyBridge
open Response.ER Response.SATGraph Function Equiv Fintype Finset

variable {I J : Type} [Fintype I] [Fintype J]

def Without {A : Type} (a : A) := {b : A // b ≠ a}

instance withoutFintype {A : Type} [Fintype A] (a : A) : Fintype (Without a) := by
  unfold Without
  infer_instance

def deletePin (i : I) (j : J) (e : {e : I ↪ J // e i = j}) : Without i ↪ Without j := by
  refine ⟨fun x => ⟨e.val x.val,?_⟩,?_⟩
  · exact fun h => x.property (e.val.injective (h.trans e.property.symm))
  · intro x y h
    exact Subtype.ext (e.val.injective (congrArg Subtype.val h))

def insertPin (i : I) (j : J) (e : Without i ↪ Without j) : {e : I ↪ J // e i = j} := by
  let f (x : I) := if hx : x = i then j else (e ⟨x,hx⟩).val
  have hf : Injective f := by
    intro x y h
    by_cases hx : x = i
    · by_cases hy : y = i
      · exact hx.trans hy.symm
      · have he : j = (e ⟨y,hy⟩).val := by simpa [f,hx,hy] using h
        exact ((e ⟨y,hy⟩).property he.symm).elim
    · by_cases hy : y = i
      · have he : (e ⟨x,hx⟩).val = j := by simpa [f,hx,hy] using h
        exact ((e ⟨x,hx⟩).property he).elim
      · have he : (e ⟨x,hx⟩).val = (e ⟨y,hy⟩).val := by simpa [f,hx,hy] using h
        exact congrArg Subtype.val (e.injective (Subtype.ext he))
  exact ⟨⟨f,hf⟩,by simp [f]⟩

def deleteInsertPin (i : I) (j : J) :
    {e : I ↪ J // e i = j} ≃ (Without i ↪ Without j) where
  toFun := deletePin i j
  invFun := insertPin i j
  left_inv e := by
    apply Subtype.ext
    apply Embedding.ext
    intro x
    by_cases hx : x = i
    · subst x
      simpa using ((insertPin i j (deletePin i j e)).property).trans e.property.symm
    · change (if h : x = i then j else (deletePin i j e ⟨x,h⟩).val) = e.val x
      rw [dite_eq_right hx]
      rfl
  right_inv e := by
    apply Embedding.ext
    intro x
    apply Subtype.ext
    change (if h : x.val = i then j else (e ⟨x.val,h⟩).val) = (e x).val
    rw [dite_eq_right x.property]
    exact congrArg (fun y : Without j => y.val) (congrArg e (Subtype.ext rfl))

private def renameEvalFiber (i : I) (j j' : J) :
    {e : I ↪ J // e i = j} ≃ {e : I ↪ J // e i = j'} := by
  let e : (I ↪ J) ≃ (I ↪ J) :=
    { toFun := fun u => u.trans (Equiv.swap j j').toEmbedding
      invFun := fun u => u.trans (Equiv.swap j j').toEmbedding
      left_inv := fun u => Embedding.ext fun x => Equiv.swap_apply_self _ _ _
      right_inv := fun u => Embedding.ext fun x => Equiv.swap_apply_self _ _ _ }
  apply Equiv.subtypeEquiv e
  intro u
  change u i = j ↔ Equiv.swap j j' (u i) = j'
  constructor
  · intro h
    simp [h]
  · intro h
    exact (Equiv.swap j j').injective (h.trans (Equiv.swap_apply_left j j').symm)

theorem uniform_embed_partner [Nonempty (I ↪ J)] [Nonempty J] (i : I) (f : J → ℝ) :
    Probe.avg (Probe.uniform (I ↪ J)) (fun e => f (e i)) = Probe.avg (Probe.uniform J) f :=
  uniform_image (fun e : I ↪ J => e i) (fun j j' => Fintype.card_congr (renameEvalFiber i j j')) f

noncomputable def embedFiberLaw (i : I) (j : J) [Nonempty (I ↪ J)] :
    Probe.Law {e : I ↪ J // e i = j} := by
  let e := Classical.choice (inferInstance : Nonempty (I ↪ J))
  let ne : Nonempty {d : I ↪ J // d i = j} :=
    ⟨renameEvalFiber i (e i) j ⟨e,rfl⟩⟩
  exact Probe.uniform _

/-- Pinning a designated source gives the actual disintegration of the
uniform injection. After disintegration, deleteInsertPin identifies the
remaining physical injection. -/
theorem uniform_embed_disintegrate [Nonempty (I ↪ J)] [Nonempty J] (i : I)
    (f : (I ↪ J) → ℝ) :
    Probe.avg (Probe.uniform (I ↪ J)) f =
      Probe.avg (Probe.uniform J) (fun j => Probe.avg (embedFiberLaw i j) (fun e => f e.val)) := by
  let e := Classical.choice (inferInstance : Nonempty (I ↪ J))
  let : ∀ j : J, Nonempty {d : I ↪ J // d i = j} :=
    fun j => ⟨renameEvalFiber i (e i) j ⟨e,rfl⟩⟩
  exact uniform_sigma (Equiv.sigmaFiberEquiv (fun u : I ↪ J => u i))
    (fun j => Fintype.card_congr (renameEvalFiber i j (e i))) f

theorem uniform_delete_pin [Nonempty (I ↪ J)] (i : I) (j : J)
    (f : (Without i ↪ Without j) → ℝ) :
    let e := Classical.choice (inferInstance : Nonempty (I ↪ J))
    letI : Nonempty (Without i ↪ Without j) :=
      ⟨deletePin i j (renameEvalFiber i (e i) j ⟨e,rfl⟩)⟩
    Probe.avg (embedFiberLaw i j) (fun e => f (deletePin i j e)) =
      Probe.avg (Probe.uniform (Without i ↪ Without j)) f := by
  dsimp only
  unfold Probe.avg embedFiberLaw
  rw [← Equiv.sum_comp (deleteInsertPin i j)]
  simp only [Probe.uniform]
  rw [← Fintype.card_congr (deleteInsertPin i j)]
  rfl


abbrev Remaining (t : Finset J) := {j : J // j ∉ t}

private theorem multiply_uniform_avg {A : Type} [Fintype A] [Nonempty A] (f : A → ℝ) :
    (Fintype.card A : ℝ) * Probe.avg (Probe.uniform A) f = ∑ a, f a := by
  have hp : 0 < (Fintype.card A : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  simp only [Probe.avg,Probe.uniform,← Finset.mul_sum,← mul_assoc,mul_inv_cancel₀ hp.ne',one_mul]

/-- Removing old socket partners changes any [0,1] reader by at most the
actual removed fraction of the relevant colour class. This comparison
allows the removed set to have been chosen adaptively, before this draw. -/
theorem uniform_removed_gap [Nonempty J] (t : Finset J) [Nonempty (Remaining t)]
    (f : J → ℝ) (h0 : ∀ j, 0 ≤ f j) (h1 : ∀ j, f j ≤ 1) :
    |Probe.avg (Probe.uniform (Remaining t)) (fun j => f j.val) -
      Probe.avg (Probe.uniform J) f| ≤ (t.card : ℝ) / Fintype.card J := by
  let N := (Fintype.card J : ℝ)
  let K := (Fintype.card (Remaining t) : ℝ)
  let H := (t.card : ℝ)
  let a := Probe.avg (Probe.uniform J) f
  let b := Probe.avg (Probe.uniform (Remaining t)) (fun j => f j.val)
  let removed := ∑ j : {u : J // u ∈ t}, f j.val
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hb0 : 0 ≤ b := Probe.nonneg (Probe.uniform (Remaining t))
    (f := fun j => f j.val) (fun j => h0 j.val)
  have hb1 : b ≤ 1 := (Probe.mono (Probe.uniform (Remaining t))
    (f := fun j => f j.val) (g := fun _ => 1) (fun j => h1 j.val)).trans_eq (Probe.avg_const _ _)
  have hNKh : N = K+H := by
    have hsub := Fintype.card_subtype_compl (fun j : J => j ∈ t)
    change Fintype.card (Remaining t) = Fintype.card J - Fintype.card t at hsub
    rw [Fintype.card_coe] at hsub
    have hcard := Finset.card_le_univ t
    have hNnat : Fintype.card J = Fintype.card (Remaining t) + t.card := by omega
    simpa [N,K,H,Nat.cast_add] using congrArg (fun x : ℕ => (x : ℝ)) hNnat
  have hNa : N*a = K*b+removed := by
    change (Fintype.card J : ℝ)*Probe.avg (Probe.uniform J) f = _
    rw [multiply_uniform_avg, show K*b = ∑ j : Remaining t, f j.val from multiply_uniform_avg _]
    have hsum := Fintype.sum_subtype_add_sum_subtype (fun j : J => j ∈ t) f
    rw [add_comm]
    have hi : Subtype.fintype (fun j : J => j ∈ t) = Finset.Subtype.fintype t :=
      Subsingleton.elim _ _
    rw [hi] at hsum
    simpa only [removed,Remaining] using hsum.symm
  have hlow : 0 ≤ removed := Finset.sum_nonneg fun j _ => h0 j.val
  have hhi : removed ≤ H := by
    calc
      _ ≤ ∑ j : {u : J // u ∈ t}, (1 : ℝ) := Finset.sum_le_sum fun j _ => h1 j.val
      _ = H := by simp [H]
  have heq : N*(b-a) = H*b-removed := by
    rw [mul_sub, hNa, hNKh]
    ring
  change |b-a| ≤ H/N
  apply (le_div_iff₀ hN).mpr
  have habs : |b-a| * N = |N*(b-a)| := by rw [abs_mul,abs_of_pos hN,mul_comm]
  rw [habs,heq,abs_le]
  have hh0 : 0 ≤ H*b := mul_nonneg (Nat.cast_nonneg _) hb0
  have hh1 : H*b ≤ H := mul_le_of_le_one_right (Nat.cast_nonneg _) hb1
  constructor <;> linarith

#print axioms uniform_removed_gap

#print axioms deleteInsertPin
#print axioms uniform_embed_partner
#print axioms uniform_embed_disintegrate
#print axioms uniform_delete_pin
end Response.SATModel.EnergyBridge
