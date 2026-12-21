module

public import TrueFourCycleIndependentOffNativeTrueLongRootForkEndpointCleanRelative
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Matrix
open scoped Classical BigOperators
noncomputable section

def offLongRootListPathWeight {I : Type*} (P : Matrix I I ℝ) :
    List I → I → I → ℝ
  | [],x,y=>P x y
  | z::L,x,y=>P x z*offLongRootListPathWeight P L z y

theorem off_long_root_endpoint_list_weight {I : Type*} (P : Matrix I I ℝ)
    (j : ℕ) (w : Fin j→I) (x y : I) :
    offLongRootEndpointWordWeight P j x y w =
      offLongRootListPathWeight P (List.ofFn w) x y := by
  induction j generalizing x with
  | zero => simp [offLongRootEndpointWordWeight,offLongRootListPathWeight]
  | succ j ih =>
    rw [List.ofFn_succ,offLongRootListPathWeight,offLongRootEndpointWordWeight,ih]

theorem off_long_root_endpoint_split_weight {I : Type*} (P : Matrix I I ℝ)
    (A B : List I) (x y z : I) :
    offLongRootListPathWeight P (A++y::B) x z =
      offLongRootListPathWeight P A x y*offLongRootListPathWeight P B y z := by
  induction A generalizing x with
  | nil => rfl
  | cons u A ih =>
    simp only [List.cons_append,offLongRootListPathWeight,ih,mul_assoc]

/-- Exact two pinned occurrences; this applies to the original endpoint
tape after decoding the three free intervals, including empty ones. -/
theorem off_long_root_positive_repeat_read_weight
    {I : Type*} (P : Matrix I I ℝ) (s y : I)
    (a b c : ℕ) (u : Fin a→I) (v : Fin b→I) (w : Fin c→I)
    (j : ℕ) (t : Fin j→I)
    (h : List.ofFn t = List.ofFn u ++ y::(List.ofFn v ++ y::List.ofFn w)) :
    offLongRootEndpointWordWeight P j s s t =
      offLongRootEndpointWordWeight P a s y u *
      offLongRootEndpointWordWeight P b y y v *
      offLongRootEndpointWordWeight P c y s w := by
  simp only [off_long_root_endpoint_list_weight,h,off_long_root_endpoint_split_weight,mul_assoc]

theorem off_long_root_initial_repeat_read_weight
    {I : Type*} (P : Matrix I I ℝ) (s : I)
    (a b : ℕ) (u : Fin a→I) (v : Fin b→I)
    (j : ℕ) (t : Fin j→I)
    (h : List.ofFn t = List.ofFn u ++ s::List.ofFn v) :
    offLongRootEndpointWordWeight P j s s t =
      offLongRootEndpointWordWeight P a s s u *
      offLongRootEndpointWordWeight P b s s v := by
  simp only [off_long_root_endpoint_list_weight,h,off_long_root_endpoint_split_weight]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
