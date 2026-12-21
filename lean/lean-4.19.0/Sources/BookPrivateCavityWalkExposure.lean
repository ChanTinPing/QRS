module

public import BookPrivateCavityWheelInitial
@[expose] public section

namespace JSP960.BookPrivateCavity
open scoped BigOperators

section Expose
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (adj : V → V → Prop) [DecidableRel adj]

/-- After fixing a rooted tree vertex or a cycle, each remaining vertex
is exposed as a neighbour of one of the previously exposed vertices. -/
def ExposureLayout (b n : ℕ) :=
  (i : Fin n) → Fin (b+i.1)

abbrev ExposedTuple (b n : ℕ) (lay : ExposureLayout b n)
    (anchors : Finset (Fin b → V)) :=
  {f : Fin (b+n) → V //
    (fun j : Fin b => f ⟨j.1,by omega⟩) ∈ anchors ∧
    ∀ i : Fin n, adj (f ⟨(lay i).1,by have := (lay i).2; omega⟩)
      (f ⟨b+i.1,by omega⟩)}

theorem exposedTuple_card {Δ : ℕ}
    (hDegree : ∀ v : V, Fintype.card {w // adj v w} ≤ Δ)
    (b n : ℕ) (lay : ExposureLayout b n) (anchors : Finset (Fin b → V)) :
    Fintype.card (ExposedTuple adj b n lay anchors) ≤ anchors.card * Δ^n := by
  classical
  induction n with
  | zero =>
    simp only [pow_zero,mul_one]
    let f (x : ExposedTuple adj b 0 lay anchors) : anchors := ⟨_,x.2.1⟩
    rw [← Fintype.card_coe]
    apply Fintype.card_le_of_injective f
    intro x y h
    apply Subtype.ext
    ext j
    exact congrFun (congrArg Subtype.val h) (Fin.cast (Nat.add_zero b) j)
  | succ n ih =>
    let preLay : ExposureLayout b n := fun i => lay i.castSucc
    let S := ExposedTuple adj b n preLay anchors
    let T := ExposedTuple adj b (n+1) lay anchors
    let p (s : S) : V := s.1 (lay (Fin.last n))
    let encode (x : T) : Σ s : S, {z // adj (p s) z} := by
      let z : Fin (b+n) → V := Fin.init x.1
      have he : (fun j : Fin b => z ⟨j.1,by omega⟩) ∈ anchors := x.2.1
      have hpre (i : Fin n) :
          adj (z ⟨(preLay i).1,by have := (preLay i).2; omega⟩)
            (z ⟨b+i.1,by omega⟩) := x.2.2 i.castSucc
      let s : S := ⟨z,he,hpre⟩
      exact ⟨s,⟨x.1 (Fin.last (b+n)),x.2.2 (Fin.last n)⟩⟩
    have he : Function.Injective encode := by
      intro x y h
      apply Subtype.ext
      have h1 := congrArg (fun v : Σ s : S, {z // adj (p s) z} => v.1.1) h
      have h2 := congrArg (fun v : Σ s : S, {z // adj (p s) z} => v.2.1) h
      change Fin.init x.1 = Fin.init y.1 at h1
      change x.1 (Fin.last (b+n)) = y.1 (Fin.last (b+n)) at h2
      exact (Fin.snoc_init_self x.1).symm.trans ((congrArg₂ (@Fin.snoc (b+n) (fun _ => V)) h1 h2).trans (Fin.snoc_init_self y.1))
    calc
      _ ≤ Fintype.card (Σ s : S, {z // adj (p s) z}) := Fintype.card_le_of_injective encode he
      _ ≤ Fintype.card S * Δ := by
        rw [Fintype.card_sigma]
        calc
          _ ≤ ∑ _s : S, Δ := Finset.sum_le_sum (fun s _ => hDegree (p s))
          _ = _ := by simp
      _ ≤ _ := by
        simpa [S,pow_succ,mul_assoc] using Nat.mul_le_mul_right Δ (ih preLay)


theorem count_tree_pattern {Δ k uv : ℕ} {D : ℝ} (hD : 1 ≤ D)
    (hΔ : (Δ:ℝ) ≤ 2*D) (hDegree : ∀ v : V, Fintype.card {w // adj v w} ≤ Δ)
    {n : ℕ} (hn : n ≤ k/2) (lay : ExposureLayout 1 n)
    (anchors : Finset (Fin 1 → V)) (hAnchors : anchors.card ≤ uv) :
    (Fintype.card (ExposedTuple adj 1 n lay anchors) : ℝ) ≤ (uv:ℝ)*(2*D)^(k/2) := by
  have h := exposedTuple_card adj hDegree 1 n lay anchors
  have h' : (Fintype.card (ExposedTuple adj 1 n lay anchors) : ℝ) ≤
      (anchors.card:ℝ) * (Δ:ℝ)^n := by exact_mod_cast h
  refine h'.trans (mul_le_mul (Nat.cast_le.mpr hAnchors) ?_ (by positivity) (Nat.cast_nonneg _))
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hΔ _).trans (pow_le_pow_right₀ (by linarith) hn)

theorem count_cycle_pattern {Δ k : ℕ} {D C : ℝ} (hD : 1 ≤ D)
    (hΔ : (Δ:ℝ) ≤ 2*D) (hDegree : ∀ v : V, Fintype.card {w // adj v w} ≤ Δ)
    (hC : 0 ≤ C) {b n : ℕ} (hn : b+n < k) (lay : ExposureLayout b n)
    (anchors : Finset (Fin b → V)) (hAnchors : (anchors.card:ℝ) ≤ C*D^b) :
    (Fintype.card (ExposedTuple adj b n lay anchors) : ℝ) ≤ C*2^k*D^(k-1) := by
  have h := exposedTuple_card adj hDegree b n lay anchors
  have h' : (Fintype.card (ExposedTuple adj b n lay anchors) : ℝ) ≤
      (anchors.card:ℝ) * (Δ:ℝ)^n := by exact_mod_cast h
  refine h'.trans ?_
  calc
    _ ≤ (C*D^b)*(2*D)^n :=
      mul_le_mul hAnchors (pow_le_pow_left₀ (Nat.cast_nonneg _) hΔ _) (by positivity)
        (mul_nonneg hC (pow_nonneg (by linarith) _))
    _ = C*2^n*D^(b+n) := by rw [mul_pow,pow_add]; ring
    _ ≤ _ := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) hC
      · exact pow_le_pow_right₀ hD (by omega)
      · exact pow_nonneg (by linarith) _
      · exact mul_nonneg hC (by positivity)

end Expose


section WalkTuple
variable {V : Type*} [Fintype V] [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj]

abbrev WalkTuple (n : ℕ) (v w : V) := {f : Fin (n+1) → V //
  f 0 = v ∧ (∀ i : Fin n, adj (f i.castSucc) (f i.succ)) ∧ f (Fin.last n) = w}

noncomputable def walkTupleSplit (n : ℕ) (v w : V) :
    WalkTuple adj (n+1) v w ≃ (Σ u : {u // adj v u}, WalkTuple adj n u.1 w) where
  toFun f := by
    let u : {u // adj v u} := ⟨f.1 (Fin.succ 0),by
      have h := f.2.2.1 (0 : Fin (n+1))
      simpa [f.2.1] using h⟩
    exact ⟨u,⟨fun i => f.1 i.succ,rfl, (fun i => f.2.2.1 i.succ), f.2.2.2⟩⟩
  invFun g := by
    let f : Fin (n+1+1) → V := Fin.cons v g.2.1
    refine ⟨f,rfl,?_,?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · change adj v (g.2.1 0)
        rw [g.2.2.1]
        exact g.1.2
      · exact g.2.2.2.1 j
    · exact g.2.2.2.2
  left_inv f := by
    apply Subtype.ext
    ext i
    refine Fin.cases ?_ (fun _ => rfl) i
    exact f.2.1.symm
  right_inv g := by
    cases g with
    | mk u f =>
      have hu : f.1 0 = u.1 := f.2.1
      have h : (⟨f.1 0,by rw [hu]; exact u.2⟩ : {u // adj v u}) = u := Subtype.ext hu
      change (⟨⟨f.1 0,by rw [hu]; exact u.2⟩,⟨f.1,rfl, f.2.2.1, f.2.2.2⟩⟩ :
        Σ u : {u // adj v u}, WalkTuple adj n u.1 w) = ⟨u,f⟩
      apply Sigma.ext h
      apply (Subtype.heq_iff_coe_eq (fun _ => by simp only [hu])).mpr
      rfl

theorem walkTuple_card (n : ℕ) (v w : V) :
    Fintype.card (WalkTuple adj n v w) = closedWalkCone adj n v w := by
  classical
  induction n generalizing v with
  | zero =>
    have hu (y : WalkTuple adj 0 v w) (i : Fin (0+1)) : y.1 i = v := by
      have h : i = 0 := Fin.ext (by have hi := i.2; change i.1 = 0; omega)
      rw [h,y.2.1]
    by_cases h : v = w
    · let : Unique (WalkTuple adj 0 v w) :=
        ⟨⟨⟨fun _ => v,rfl, (fun i => Fin.elim0 i), h⟩⟩,fun a => Subtype.ext (funext (hu a))⟩
      rw [closedWalkCone,ite_eq_left h]
      exact Fintype.card_unique
    · let : IsEmpty (WalkTuple adj 0 v w) := ⟨fun a => h ((hu a _).symm.trans a.2.2.2)⟩
      rw [closedWalkCone,ite_eq_right h]
      exact Fintype.card_of_isEmpty
  | succ n ih =>
    rw [Fintype.card_congr (walkTupleSplit adj n v w),Fintype.card_sigma,closedWalkCone]
    simp_rw [ih]
    rw [← Finset.sum_filter]
    symm
    exact Finset.sum_subtype _ (by simp) _


abbrev CycleTuple (r : ℕ) :=
  {f : Fin (r+3) → V // ∀ i : Fin (r+3), adj (f i) (f (rimNext i))}

noncomputable def splitClosedWalk (r : ℕ) :
    (Σ v : V, WalkTuple adj (r+3) v v) ≃ CycleTuple adj r where
  toFun w := by
    let f := Fin.init w.2.1
    refine ⟨f,?_⟩
    intro i
    have h := w.2.2.2.1 i
    by_cases hi : i.1+1 < r+3
    · have hu : (rimNext i).castSucc = i.succ := Fin.ext (by simp [rimNext,hi])
      change adj (w.2.1 i.castSucc) (w.2.1 ((rimNext i).castSucc))
      rw [hu]
      exact h
    · have hu : rimNext i = 0 := dite_eq_right hi
      have hl : i.succ = Fin.last (r+3) := Fin.ext (by
        have := i.2
        change i.1+1 = r+3
        omega)
      change adj (w.2.1 i.castSucc) (w.2.1 ((rimNext i).castSucc))
      rw [hu]
      change adj (w.2.1 i.castSucc) (w.2.1 0)
      rw [w.2.2.1]
      rw [hl,w.2.2.2.2] at h
      exact h
  invFun f := by
    let w : Fin (r+3+1) → V := Fin.snoc f.1 (f.1 0)
    refine ⟨f.1 0, ⟨w, ?_, ?_, ?_⟩⟩
    · change (@Fin.snoc (r+3) (fun _ => V) f.1 (f.1 0)) ((0 : Fin (r+3)).castSucc) = f.1 0
      rw [Fin.snoc_castSucc]
    · intro i
      have h := f.2 i
      by_cases hi : i.1+1 < r+3
      · have hu : (rimNext i).castSucc = i.succ := Fin.ext (by simp [rimNext,hi])
        rw [← hu]
        simpa only [w,Fin.snoc_castSucc] using h
      · have hu : rimNext i = 0 := dite_eq_right hi
        have hl : i.succ = Fin.last (r+3) := Fin.ext (by
          have := i.2
          change i.1+1 = r+3
          omega)
        rw [hl]
        simpa only [w,Fin.snoc_castSucc,Fin.snoc_last,hu] using h
    · dsimp [w]
      rw [Fin.snoc_last]
  left_inv w := by
    have ht : (Fin.init w.2.1) 0 = w.1 := w.2.2.1
    apply Sigma.ext ht
    apply (Subtype.heq_iff_coe_eq (fun _ => by simp only [ht])).mpr
    change Fin.snoc (Fin.init w.2.1) ((Fin.init w.2.1) 0) = w.2.1
    rw [ht]
    exact (congrArg (fun v => Fin.snoc (Fin.init w.2.1) v) w.2.2.2.2.symm).trans
      (Fin.snoc_init_self w.2.1)
  right_inv f := by
    apply Subtype.ext
    change Fin.init (@Fin.snoc (r+3) (fun _ => V) f.1 (f.1 0)) = f.1
    simp

theorem cycleTuple_card (r : ℕ) : Fintype.card (CycleTuple adj r) = closedWalkCount adj (r+3) := by
  classical
  rw [← Fintype.card_congr (splitClosedWalk adj r),Fintype.card_sigma,closedWalkCount]
  simp_rw [walkTuple_card]

end WalkTuple

end JSP960.BookPrivateCavity

