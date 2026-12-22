module

public import CriticalQueryShortPieceReferenceLaw
@[expose] public section

/-! Splitting at the last vertex of a topological short-piece order
is exact also for tests, not just for the normalizing partition sum. -/
namespace JSP960.CriticalQuery.Predictable
open Finset FixedSample
noncomputable section
variable {V : Type*} [Fintype V]

theorem earlier_product_expectation_snoc (d : V) {m : ℕ}
    (K : (Fin (m+1)→V)→Fin (m+1)→FiniteLaw V) (hK : EarlierOnly K)
    (f : (Fin (m+1)→V)→ℝ) :
    (∑ v : Fin (m+1)→V,(∏ i,(K v i).mass (v i))*f v)=
      ∑ u : Fin m→V,
        (∏ i,(K (Fin.snoc (α:=fun _=>V) u d) i.castSucc).mass (u i))*
        (∑ x,(K (Fin.snoc (α:=fun _=>V) u d) (Fin.last m)).mass x*
          f (Fin.snoc (α:=fun _=>V) u x)) := by
  have hCast (u : Fin m→V) (x : V) (i : Fin m) :
      K (Fin.snoc (α:=fun _=>V) u x) i.castSucc=K (Fin.snoc (α:=fun _=>V) u d) i.castSucc := by
    apply hK i.castSucc
    intro j hj
    refine Fin.lastCases ?_ (fun k hk=>?_) j hj
    · intro H
      change m < i.val at H
      exact (not_lt_of_ge i.isLt.le H).elim
    · simp only [Fin.snoc_castSucc]
  have hLast (u : Fin m→V) (x : V) :
      K (Fin.snoc (α:=fun _=>V) u x) (Fin.last m)=K (Fin.snoc (α:=fun _=>V) u d) (Fin.last m) := by
    apply hK (Fin.last m)
    intro j hj
    refine Fin.lastCases ?_ (fun k hk=>?_) j hj
    · exact fun hh=>(lt_irrefl _ hh).elim
    · simp only [Fin.snoc_castSucc]
  let E := Fin.snocEquiv (fun _ : Fin (m+1)=>V)
  calc
    _=∑ z : V×(Fin m→V),(∏ i,(K (E z) i).mass (E z i))*f (E z) :=
      (Fintype.sum_equiv E _ _ (fun _=>rfl)).symm
    _=_ := by
      rw [Fintype.sum_prod_type,sum_comm]
      apply sum_congr rfl
      intro u _
      change (∑ x : V,(∏ i,(K (Fin.snoc u x) i).mass (Fin.snoc (α:=fun _=>V) u x i))*
        f (Fin.snoc u x))=_
      simp only [Fin.prod_univ_castSucc,hCast,hLast,Fin.snoc_castSucc,Fin.snoc_last,mul_assoc,←mul_sum]

def shortenedParent {m : ℕ} (pa : Fin (m+1)→Option (Fin (m+1))) (i : Fin m) : Option (Fin m) :=
  (pa i.castSucc).bind (fun j=>if h : j.val < m then some ⟨j.val,h⟩ else none)

theorem shortenedParent_earlier {m : ℕ} (pa : Fin (m+1)→Option (Fin (m+1)))
    (hP : ∀ i j,pa i=some j→j < i) :
    ∀ i j,shortenedParent pa i=some j→j < i := by
  intro i j hij
  unfold shortenedParent at hij
  cases hp : pa i.castSucc with
  | none => simp [hp] at hij
  | some k =>
    have H := hP _ _ hp
    change k.val < i.val at H
    have hkm : k.val < m := H.trans i.isLt
    rw [hp] at hij
    change (if h : k.val < m then some (⟨k.val,h⟩ : Fin m) else none)=some j at hij
    rw [dite_eq_left hkm,Option.some.injEq] at hij
    subst j
    exact H

theorem shortenedParent_kernel (U : FiniteLaw V) (P : V→FiniteLaw V) {m : ℕ}
    (pa : Fin (m+1)→Option (Fin (m+1))) (hP : ∀ i j,pa i=some j→j < i)
    (v : Fin m→V) (x : V) (i : Fin m) :
    shortPieceKernel U P pa (Fin.snoc (α:=fun _=>V) v x) i.castSucc=
      shortPieceKernel U P (shortenedParent pa) v i := by
  cases hp : pa i.castSucc with
  | none => simp [shortPieceKernel,shortenedParent,hp]
  | some j =>
    have H := hP _ _ hp
    change j.val < i.val at H
    have hJ : j.val < m := H.trans i.isLt
    have he : j=(⟨j.val,hJ⟩ : Fin m).castSucc := rfl
    have hs : shortenedParent pa i=some ⟨j.val,hJ⟩ := by
      unfold shortenedParent
      rw [hp]
      change (if h : j.val < m then some (⟨j.val,h⟩ : Fin m) else none)=_
      rw [dite_eq_left hJ]
    simp only [shortPieceKernel,hp,hs]
    have heval : Fin.snoc (α:=fun _=>V) v x j=v ⟨j.val,hJ⟩ := by
      have hj : Fin.snoc (α:=fun _=>V) v x ((⟨j.val,hJ⟩ : Fin m).castSucc)=v ⟨j.val,hJ⟩ :=
        by simp only [Fin.snoc_castSucc]
      exact hj
    rw [heval]

theorem short_piece_expectation_snoc (d : V) {m : ℕ}
    (U : FiniteLaw V) (P : V→FiniteLaw V)
    (pa : Fin (m+1)→Option (Fin (m+1))) (hP : ∀ i j,pa i=some j→j < i)
    (f : (Fin (m+1)→V)→ℝ) :
    pathMean (shortPieceLaw d U P pa hP) f=
      pathMean (shortPieceLaw d U P (shortenedParent pa) (shortenedParent_earlier pa hP))
        (fun u=>pathMean (shortPieceKernel U P pa (Fin.snoc (α:=fun _=>V) u d) (Fin.last m))
          (fun x=>f (Fin.snoc (α:=fun _=>V) u x))) := by
  have H := earlier_product_expectation_snoc d (shortPieceKernel U P pa)
    (short_piece_kernel_is_earlier U P pa hP) f
  simp_rw [shortenedParent_kernel U P pa hP] at H
  exact H

#print axioms short_piece_expectation_snoc
end
end JSP960.CriticalQuery.Predictable
