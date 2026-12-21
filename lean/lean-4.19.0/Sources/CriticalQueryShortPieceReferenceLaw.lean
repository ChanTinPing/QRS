module

public import CriticalQueryActualReducedStencilAtom
public import Mathlib.Data.Fin.Tuple.Basic
@[expose] public section

/-! Algebra for the independent short-piece reference. Arbitrary
topologically ordered parent rules give a normalized product of
edge kernels, even if the kernels are not identical. -/
namespace JSP960.CriticalQuery.Predictable
open Finset FixedSample
noncomputable section
variable {V : Type*} [Fintype V]

def EarlierOnly {n : ℕ} (K : (Fin n→V)→Fin n→FiniteLaw V) : Prop :=
  ∀ i a b,(∀ j : Fin n,j < i→a j=b j)→K a i=K b i

theorem normalized_earlier_kernel_product (d : V) (n : ℕ)
    (K : (Fin n→V)→Fin n→FiniteLaw V) (hK : EarlierOnly K) :
    (∑ v : Fin n→V,∏ i,(K v i).mass (v i))=1 := by
  induction n with
  | zero =>
    letI : Unique (Fin 0→V) := ⟨⟨fun j=>j.elim0⟩,fun f=>funext (fun j=>j.elim0)⟩
    simp only [Finset.univ_eq_empty,prod_empty,sum_const,card_univ,Fintype.card_unique,nsmul_eq_mul,
      Nat.cast_one,mul_one]
  | succ n ih =>
    let Q : (Fin n→V)→Fin n→FiniteLaw V := fun v i=>K (Fin.snoc (α:=fun _=>V) v d) i.castSucc
    have hQ : EarlierOnly Q := by
      intro i v w hv
      apply hK i.castSucc
      intro j hj
      refine Fin.lastCases ?_ (fun k hk=>?_) j hj
      · intro HH
        change n < i.val at HH
        exact (not_lt_of_ge i.isLt.le HH).elim
      · change Fin.snoc (α:=fun _=>V) v d k.castSucc=Fin.snoc (α:=fun _=>V) w d k.castSucc
        simp only [Fin.snoc_castSucc]
        exact hv k hk
    have hCast (u : Fin n→V) (x : V) (i : Fin n) :
        K (Fin.snoc (α:=fun _=>V) u x) i.castSucc=Q u i := by
      apply hK i.castSucc
      intro j hj
      refine Fin.lastCases ?_ (fun k hk=>?_) j hj
      · intro HH
        change n < i.val at HH
        exact (not_lt_of_ge i.isLt.le HH).elim
      · simp only [Fin.snoc_castSucc]
    have hLast (u : Fin n→V) (x : V) :
        K (Fin.snoc (α:=fun _=>V) u x) (Fin.last n)=K (Fin.snoc (α:=fun _=>V) u d) (Fin.last n) := by
      apply hK (Fin.last n)
      intro j hj
      refine Fin.lastCases ?_ (fun k hk=>?_) j hj
      · exact fun hh=>(lt_irrefl _ hh).elim
      · simp only [Fin.snoc_castSucc]
    let E := Fin.snocEquiv (fun _ : Fin (n+1)=>V)
    calc
      _=(∑ z : V×(Fin n→V),∏ i,(K (E z) i).mass (E z i)) :=
        (Fintype.sum_equiv E _ _ (fun _=>rfl)).symm
      _=(∑ u : Fin n→V,∏ i,(Q u i).mass (u i)) := by
        rw [Fintype.sum_prod_type,sum_comm]
        apply sum_congr rfl
        intro u _
        change (∑ x : V,∏ i,(K (Fin.snoc (α:=fun _=>V) u x) i).mass (Fin.snoc (α:=fun _=>V) u x i))=_
        simp only [Fin.prod_univ_castSucc,hCast,hLast,Fin.snoc_castSucc,Fin.snoc_last,←mul_sum,
          FiniteLaw.total,mul_one]
      _=1 := ih Q hQ

/-- An independently generated piece can start from any probability law.
The other vertices use the given transition at their designated earlier
parent. -/
def shortPieceKernel {n : ℕ} (U : FiniteLaw V) (P : V→FiniteLaw V)
    (pa : Fin n→Option (Fin n)) (v : Fin n→V) (i : Fin n) : FiniteLaw V :=
  match pa i with
  | none => U
  | some j => P (v j)

theorem short_piece_kernel_is_earlier {n : ℕ} (U : FiniteLaw V) (P : V→FiniteLaw V)
    (pa : Fin n→Option (Fin n)) (hP : ∀ i j,pa i=some j→j < i) :
    EarlierOnly (shortPieceKernel U P pa) := by
  intro i a b h
  unfold shortPieceKernel
  cases hPa : pa i with
  | none => rfl
  | some j =>
      change P (a j)=P (b j)
      rw [h j (hP i j hPa)]

def shortPieceLaw (d : V) {n : ℕ} (U : FiniteLaw V) (P : V→FiniteLaw V)
    (pa : Fin n→Option (Fin n)) (hP : ∀ i j,pa i=some j→j < i) : FiniteLaw (Fin n→V) where
  mass := fun v=>∏ i,(shortPieceKernel U P pa v i).mass (v i)
  nonneg := fun v=>prod_nonneg (fun i _=>(shortPieceKernel U P pa v i).nonneg (v i))
  total := normalized_earlier_kernel_product d n _ (short_piece_kernel_is_earlier U P pa hP)

#print axioms normalized_earlier_kernel_product
end
end JSP960.CriticalQuery.Predictable
