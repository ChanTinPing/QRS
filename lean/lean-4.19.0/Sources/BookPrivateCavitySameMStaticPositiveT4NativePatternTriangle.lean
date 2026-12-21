module

public import BookPrivateCavitySameMStaticPositiveT4NativeQuery
public import BookPrivateCavitySameMStaticActualPatternL2
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM

theorem t4_path_triangle_free {L : ℕ} (x y z : PositivePathVertex L) :
    positivePathTemplateAdj x y → positivePathTemplateAdj y z → ¬positivePathTemplateAdj x z := by
  cases x <;> cases y <;> cases z <;> simp only [positivePathTemplateAdj,not_false_eq_true] <;> try tauto
  · rename_i b i j
    intro hI hAdj hJ
    have ht : alternatingPathSide i=alternatingPathSide j := hI.trans hJ.symm
    unfold alternatingPathSide at ht
    have hp := decide_eq_decide.mp ht
    omega
  · rename_i i b j
    intro hI hJ hAdj
    have ht : alternatingPathSide i=alternatingPathSide j := hI.trans hJ.symm
    unfold alternatingPathSide at ht
    have hp := decide_eq_decide.mp ht
    omega
  · rename_i i j b
    intro hAdj hJ hI
    have ht : alternatingPathSide i=alternatingPathSide j := hI.trans hJ.symm
    unfold alternatingPathSide at ht
    have hp := decide_eq_decide.mp ht
    omega
  · omega

theorem t4_chord_endpoint_not_adjacent {L : ℕ} (hL : 2≤L) (x y : PositivePathVertex L) (b : Bool)
    (hx : positiveChordEndpoint b x) (hy : positiveChordEndpoint b y) : ¬positivePathTemplateAdj x y := by
  rcases hx with h|⟨_,h⟩ <;> rcases hy with g|⟨_,g⟩ <;> subst x <;> subst y <;>
    simp only [positivePathTemplateAdj,Fin.val_zero,Fin.val_last] <;> omega

theorem t4_chord_triangle_free {L : ℕ} (hL : 2≤L) (b : Bool) (x y z : PositiveChordVertex L) :
    positiveChordTemplateAdj b x y → positiveChordTemplateAdj b y z → ¬positiveChordTemplateAdj b x z := by
  cases x <;> cases y <;> cases z <;> simp only [positiveChordTemplateAdj,not_false_eq_true] <;> try tauto
  · exact t4_path_triangle_free _ _ _
  · intro hxy hyz hxz
    exact t4_chord_endpoint_not_adjacent hL _ _ b hxz hyz hxy
  · intro hxy hyz
    exact t4_chord_endpoint_not_adjacent hL _ _ b hxy hyz
  · intro hxy hyz hxz
    exact t4_chord_endpoint_not_adjacent hL _ _ b hxy hxz hyz

end JSP960.BookPrivateCavity.SameM
