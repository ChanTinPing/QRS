module

public import Response.Cube.Station
@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Response.Cube.Station
open _root_.Response.Cube.Ideal
open _root_.Response.Cube.Ideal.Clock

variable {d m B : ℕ} {M : Mode d} {X : Space} {t : ℝ}
    {s : Station M X t B} {P R : Multiset (Bundle X)}

def Stock (s : Station M X t B) (P : Multiset (Bundle X)) :=
  ∀ l : List (Bundle X), (l : Multiset (Bundle X)) = P → s.haveList l

theorem Stock.of_list {l : List (Bundle X)} (h : s.haveList l)
    (eq : (l : Multiset (Bundle X)) = P) : s.Stock P := by
  intro m em
  exact h.change (Bundle.Gives.perm (Multiset.coe_eq_coe.mp (eq.trans em.symm)))

theorem Stock.trim (h : s.Stock P) (sub : R ≤ P) : s.Stock R := by
  obtain ⟨l,el⟩ := Quotient.exists_rep P
  intro m em
  rw [← el,← em] at sub
  exact (h l el).change (Bundle.Gives.reduce sub)

theorem Stock.expand {p : Bundle X} {l : List (Bundle X)}
    (h : s.Stock ({p} + R)) (g : Bundle.Gives p (Bundle.pack l)) :
    s.Stock ((l : Multiset (Bundle X)) + R) := by
  obtain ⟨m,em⟩ := Quotient.exists_rep R
  have av : s.haveList (p :: m) := h _ (by rw [← em]; simp)
  exact Stock.of_list (l:=l ++ m) (av.change (Bundle.Gives.split g)) (by rw [← em]; simp)

theorem list_sum (f : Fin m → Bundle X) :
    (List.ofFn f : Multiset (Bundle X)) = ∑ i, ({f i} : Multiset (Bundle X)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ,Fin.sum_univ_succ,Multiset.singleton_add,← ih (fun i => f i.succ)]
    rfl

theorem Stock.unpack (A : Space) (f : X.Ω → (iid m A).Ω)
    (h : s.Stock ({⟨iid m A,f⟩} + R)) :
    s.Stock ((∑ i : Fin m, ({⟨A,fun z => f z i⟩} : Multiset (Bundle X))) + R) := by
  simpa only [list_sum] using h.expand (Bundle.Gives.unpack A f)

end Response.Cube.Station
