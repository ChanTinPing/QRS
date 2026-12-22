module

public import CriticalQueryMonotoneBernoulli
@[expose] public section

/-!
# Compare visible exploration paths without assuming independent hidden labels
The true emission kernel can depend on the whole hidden host history.
Lift the visible reference by the true conditional hidden update. This
does not change the reference visible path law, even recursively, and it
makes the full step Hellinger charge exactly the visible charge. Impossible
true emissions get any fixed dummy hidden update.
-/
namespace JSP960.CriticalQuery.Predictable
open Finset
noncomputable section
variable {A Z : Type*} [Fintype A] [Fintype Z] [DecidableEq A]

theorem eqLaw_of_mass {X : Type*} [Fintype X] (p q : FiniteLaw X)
    (h : p.mass=q.mass) : p=q := by
  cases p; cases q; cases h
  rfl

theorem fst_map_mass (P : FiniteLaw (A×Z)) (a : A) :
    (mapLaw P Prod.fst).mass a = ∑ z, P.mass (a,z) := by
  change (∑ x : A×Z, if x.1=a then P.mass x else 0) = _
  rw [Fintype.sum_prod_type]
  have h (x : A) : (∑ z : Z, if (x,z).1=a then P.mass (x,z) else 0) =
      if x=a then ∑ z : Z, P.mass (x,z) else 0 := by
    by_cases hx : x=a <;> simp [hx]
  simp_rw [h]
  simp

def dummy (z0 : Z) : FiniteLaw Z := by
  classical
  exact {
    mass z := if z=z0 then 1 else 0
    nonneg z := by split <;> norm_num
    total := by simp
  }

def fiberUpdate (P : FiniteLaw (A×Z)) (z0 : Z) (a : A) : FiniteLaw Z :=
  if h : (mapLaw P Prod.fst).mass a = 0 then dummy z0
  else {
    mass z := P.mass (a,z)/(mapLaw P Prod.fst).mass a
    nonneg z := div_nonneg (P.nonneg _) ((mapLaw P Prod.fst).nonneg _)
    total := by rw [← sum_div,← fst_map_mass P a,div_self h]
  }

theorem join_fiberUpdate (P : FiniteLaw (A×Z)) (z0 : Z) :
    join (mapLaw P Prod.fst) (fiberUpdate P z0) = P := by
  apply eqLaw_of_mass
  funext w
  obtain ⟨a,z⟩ := w
  by_cases h : (mapLaw P Prod.fst).mass a = 0
  · have hh : P.mass (a,z) ≤ (mapLaw P Prod.fst).mass a := by
      rw [fst_map_mass]
      exact single_le_sum (s := univ) (f := fun z => P.mass (a,z))
        (fun z _ => P.nonneg (a,z)) (mem_univ z)
    rw [h] at hh
    have hz := le_antisymm hh (P.nonneg (a,z))
    change (mapLaw P Prod.fst).mass a*(fiberUpdate P z0 a).mass z = _
    rw [h,hz,zero_mul]
  · change (mapLaw P Prod.fst).mass a*(fiberUpdate P z0 a).mass z = _
    simp [fiberUpdate,h,mul_div_cancel₀]

def outputLift (P : FiniteLaw (A×Z)) (Q : FiniteLaw A) (z0 : Z) :
    FiniteLaw (A×Z) := join Q (fiberUpdate P z0)

theorem outputLift_map (P : FiniteLaw (A×Z)) (Q : FiniteLaw A) (z0 : Z) :
    (mapLaw (outputLift P Q z0) Prod.fst).mass = Q.mass := by
  funext a
  rw [fst_map_mass]
  change (∑ z, Q.mass a*(fiberUpdate P z0 a).mass z) = Q.mass a
  rw [← mul_sum,(fiberUpdate P z0 a).total,mul_one]

theorem outputLift_hsq (P : FiniteLaw (A×Z)) (Q : FiniteLaw A) (z0 : Z) :
    hsq P (outputLift P Q z0) = hsq (mapLaw P Prod.fst) Q := by
  have h := hsq_common_update (mapLaw P Prod.fst) Q (fiberUpdate P z0)
  change hsq (join (mapLaw P Prod.fst) (fiberUpdate P z0)) (outputLift P Q z0) = _ at h
  rwa [join_fiberUpdate] at h

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]

/-- Nonconstant extension of the iid projection lemma: the next visible law
may depend on all visible observations, but not on their hidden refinements. -/
theorem projected_adaptive_path (K : List X→FiniteLaw X) (L : List Y→FiniteLaw Y)
    (f : X→Y) (hk : ∀ h, (mapLaw (K h) f).mass = (L (h.map f)).mass)
    (h : List X) (n : ℕ) :
    pushMass (mapPath f n) (pathLaw K h n).mass = (pathLaw L (h.map f) n).mass := by
  classical
  induction n generalizing h with
  | zero =>
    funext y
    have he (x : Path X 0) : mapPath f 0 x = y := by cases y; rfl
    change (∑ x : Path X 0, if mapPath f 0 x = y then (pathLaw K h 0).mass x else 0) = 1
    simp only [he,ite_true,(pathLaw K h 0).total]
  | succ n ih =>
    funext w
    change (∑ z : X×Path X n, if mapPath f (n+1) z = w then
      (join (K h) (fun i => pathLaw K (i::h) n)).mass z else 0) =
      (L (h.map f)).mass w.1*(pathLaw L (w.1::h.map f) n).mass w.2
    rw [Fintype.sum_prod_type]
    have hp x z : mapPath f (n+1) (x,z) = w ↔ f x = w.1 ∧ mapPath f n z = w.2 :=
      ⟨fun e => ⟨congrArg Prod.fst e,congrArg Prod.snd e⟩,
        fun e => Prod.ext e.1 e.2⟩
    have he (x : X) : (∑ z : Path X n, if mapPath f (n+1) (x,z) = w then
        (join (K h) (fun i => pathLaw K (i::h) n)).mass (x,z) else 0) =
          (if f x = w.1 then (K h).mass x else 0)*(pathLaw L (w.1::h.map f) n).mass w.2 := by
      by_cases hf : f x = w.1
      · rw [ite_eq_left hf, ← show (x::h).map f = w.1::h.map f by simp [hf],
          ← congrFun (ih (x::h)) w.2, pushMass,mul_sum]
        exact sum_congr rfl (fun z _ => by by_cases hh : mapPath f n z=w.2 <;>
          simp [join,hp,hf,hh])
      · simp only [hp,hf,false_and,ite_false,sum_const_zero,zero_mul]
    simp only [he,← sum_mul]
    have hm : (∑ x, if f x=w.1 then (K h).mass x else 0) = (L (h.map f)).mass w.1 :=
      congrFun (hk h) w.1
    rw [hm]

def observableBill (K : List (A×Z)→FiniteLaw (A×Z)) (L : List A→FiniteLaw A) :
    List (A×Z)→ℝ
  | [] => 0
  | _::h => observableBill K L h + hsq (mapLaw (K h) Prod.fst) (L (h.map Prod.fst))

def liftPath (K : List (A×Z)→FiniteLaw (A×Z)) (L : List A→FiniteLaw A) (z0 : Z)
    (h : List (A×Z)) : FiniteLaw (A×Z) := outputLift (K h) (L (h.map Prod.fst)) z0

theorem bill_matches_remain (K : List (A×Z)→FiniteLaw (A×Z)) (L : List A→FiniteLaw A)
    (z0 : Z) (h : List (A×Z)) (e : ℝ) (he : 0≤e) :
    remain K (liftPath K L z0) e h =
      if observableBill K L h ≤ e then some (e-observableBill K L h) else none := by
  induction h with
  | nil => simp [remain,observableBill,he]
  | cons x h ih =>
    simp only [remain,observableBill,ih,liftPath,outputLift_hsq]
    let a := observableBill K L h
    let b := hsq (mapLaw (K h) Prod.fst) (L (h.map Prod.fst))
    have hb : 0≤b := sum_nonneg (fun _ _ => sq_nonneg _)
    change spend (if a≤e then some (e-a) else none) b =
      if a+b≤e then some (e-(a+b)) else none
    by_cases ha : a≤e
    · by_cases h : a+b≤e
      · have h' : b≤e-a := by linarith
        rw [ite_eq_left ha,ite_eq_left h]
        change (if b≤e-a then some ((e-a)-b) else none) = some (e-(a+b))
        rw [ite_eq_left h']
        congr 1
        ring
      · have h' : ¬ b≤e-a := by intro hh; apply h; linarith
        simp [ha,h,h',spend]
    · have h : ¬ a+b≤e := by intro hh; apply ha; linarith
      simp [ha,h,spend]

def visiblePathFail (K : List (A×Z)→FiniteLaw (A×Z)) (L : List A→FiniteLaw A)
    (n : ℕ) (e : ℝ) : ℝ :=
  failMass (pathLaw K [] n) (fun w => observableBill K L (finalHistory n [] w) ≤ e)

/-- Final usable stopped theorem: edge rates can be estimated using the
actual hidden trajectory. Only the **real** fine path's probability of
overspending the cumulative visible Hellinger bill is charged. -/
theorem visible_path_TV (K : List (A×Z)→FiniteLaw (A×Z)) (L : List A→FiniteLaw A)
    (z0 : Z) (e : ℝ) (he : 0≤e) (n : ℕ) :
    EventTVBound (pushMass (mapPath Prod.fst n) (pathLaw K [] n).mass) (pathLaw L [] n).mass
      (visiblePathFail K L n e + √e) := by
  have h0 := eventTVBound_of_predictable_stop K (liftPath K L z0) he n
  have h1 := eventTVBound_pushMass h0 (mapPath Prod.fst n)
  have h2 := projected_adaptive_path (liftPath K L z0) L Prod.fst
    (fun h => outputLift_map (K h) (L (h.map Prod.fst)) z0) [] n
  rw [h2] at h1
  change EventTVBound _ _ (failMass (pathLaw K [] n)
    (fun w => (remain K (liftPath K L z0) e (finalHistory n [] w)).isSome) + √e) at h1
  have hp : ∀ w : Path (A×Z) n,
      ((remain K (liftPath K L z0) e (finalHistory n [] w)).isSome : Prop) ↔
        observableBill K L (finalHistory n [] w) ≤ e := by
    intro w
    rw [bill_matches_remain K L z0 _ e he]
    split <;> simp_all
  simpa only [visiblePathFail,hp,List.map_nil] using h1

#print axioms outputLift_hsq
#print axioms projected_adaptive_path
#print axioms visible_path_TV
end
end JSP960.CriticalQuery.Predictable
