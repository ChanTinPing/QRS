module

public import BookPrivateCavitySameMStaticTrueDegreeGateParameterProductBound
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Set
noncomputable section

theorem DegreeGateParameterJet.mul_assoc (A B C : DegreeGateParameterJet) :
    (A.mul B).mul C=A.mul (B.mul C) := by
  rcases A with ⟨a₀,a₁,a₂,a₃⟩
  rcases B with ⟨b₀,b₁,b₂,b₃⟩
  rcases C with ⟨c₀,c₁,c₂,c₃⟩
  simp only [mul]
  congr 1 <;> funext a <;> ring

theorem DegreeGateParameterJet.one_mul (A : DegreeGateParameterJet) : (const 1).mul A=A := by
  cases A
  simp [const,mul]

theorem DegreeGateParameterJet.mul_one (A : DegreeGateParameterJet) : A.mul (const 1)=A := by
  cases A
  simp [const,mul]

theorem DegreeGateParameterJet.prod_append {T : Type*} (F : T→DegreeGateParameterJet) (A B : List T) :
    prod F (A++B)=(prod F A).mul (prod F B) := by
  induction A with
  | nil => simp [prod,one_mul]
  | cons x A ih => simp [prod,ih,mul_assoc]

theorem DegreeGateParameterJet.prod_map {S T : Type*} (F : T→DegreeGateParameterJet)
    (f : S→T) (L : List S) : prod F (L.map f)=prod (F∘f) L := by
  induction L with
  | nil => rfl
  | cons x L ih => simp [prod,ih]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
