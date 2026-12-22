module

public import CriticalQueryLiftedPhysicalSupport
@[expose] public section

/-! Reverse lift disintegration by the entire *reference* count list.
After fixing that list, the label update is the same causal fibre at
each batch. This is where deterministic forest stencils are permitted;
the corresponding assertion for the genuine marginal is not used. -/
namespace JSP960.CriticalQuery.Predictable
open Finset FixedSample Poissonization
noncomputable section
variable {A Z : Type*} [Fintype A] [DecidableEq A] [Fintype Z]

omit [Fintype A] [DecidableEq A] [Fintype Z] in
def zipCountLabels : (n : ℕ)→Path A n→Path Z n→Path (A×Z) n
  | 0,_,_ => PUnit.unit
  | n+1,a,z => ((a.1,z.1),zipCountLabels n a.2 z.2)

def fixedReferenceCountLabels (K : List (A×Z)→FiniteLaw (A×Z)) (z0 : Z) :
    (n : ℕ)→List (A×Z)→Path A n→FiniteLaw (Path Z n)
  | 0,_,_ => nilLaw
  | n+1,h,w =>
    join (fiberUpdate (K h) z0 w.1)
      (fun z=>fixedReferenceCountLabels K z0 n ((w.1,z)::h) w.2)

theorem reverse_lift_joint_count_label_factor (K : List (A×Z)→FiniteLaw (A×Z))
    (L : List A→FiniteLaw A) (z0 : Z) (n : ℕ) (h : List (A×Z))
    (a : Path A n) (z : Path Z n) :
    (pathLaw (liftPath K L z0) h n).mass (zipCountLabels n a z) =
      (pathLaw L (h.map Prod.fst) n).mass a*(fixedReferenceCountLabels K z0 n h a).mass z := by
  induction n generalizing h with
  | zero => cases a; cases z; norm_num [pathLaw,fixedReferenceCountLabels,zipCountLabels,nilLaw]
  | succ n ih =>
    obtain ⟨a,as⟩:=a
    obtain ⟨z,zs⟩:=z
    change (L (h.map Prod.fst)).mass a*(fiberUpdate (K h) z0 a).mass z*
        (pathLaw (liftPath K L z0) ((a,z)::h) n).mass (zipCountLabels n as zs)=
      ((L (h.map Prod.fst)).mass a*(pathLaw L (a::h.map Prod.fst) n).mass as)*
      ((fiberUpdate (K h) z0 a).mass z*(fixedReferenceCountLabels K z0 n ((a,z)::h) as).mass zs)
    rw [ih]
    simp only [List.map_cons]
    ring

omit [Fintype A] [DecidableEq A] [Fintype Z] in
def countLabelEquiv (n : ℕ) : Path A n×Path Z n ≃ Path (A×Z) n where
  toFun az := zipCountLabels n az.1 az.2
  invFun w := (mapPath Prod.fst n w,mapPath Prod.snd n w)
  left_inv az := by
    obtain ⟨a,z⟩:=az
    induction n with
    | zero => cases a; cases z; rfl
    | succ n ih =>
      obtain ⟨a,as⟩:=a
      obtain ⟨z,zs⟩:=z
      have h := ih as zs
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      exact Prod.ext (Prod.ext rfl h1) (Prod.ext rfl h2)
  right_inv w := by
    induction n with
    | zero => cases w; rfl
    | succ n ih =>
      obtain ⟨⟨a,z⟩,w⟩:=w
      simp only [zipCountLabels,mapPath,ih w]
      rfl

theorem reverse_lift_full_count_disintegration (K : List (A×Z)→FiniteLaw (A×Z))
    (L : List A→FiniteLaw A) (z0 : Z) (n : ℕ) (h : List (A×Z))
    (T : Path (A×Z) n→ℝ) :
    pathMean (pathLaw (liftPath K L z0) h n) T =
      pathMean (pathLaw L (h.map Prod.fst) n)
        (fun a=>pathMean (fixedReferenceCountLabels K z0 n h a)
          (fun z=>T (zipCountLabels n a z))) := by
  unfold pathMean
  calc
    _=∑ az : Path A n×Path Z n,
      (pathLaw (liftPath K L z0) h n).mass (zipCountLabels n az.1 az.2)*
        T (zipCountLabels n az.1 az.2) :=
      (Fintype.sum_equiv (countLabelEquiv n) _ _ (fun _=>rfl)).symm
    _=_ := by
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro a _
      simp_rw [reverse_lift_joint_count_label_factor, mul_assoc, ← mul_sum]

#print axioms reverse_lift_full_count_disintegration
end
end JSP960.CriticalQuery.Predictable

