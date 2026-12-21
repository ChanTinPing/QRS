module

public import BookPrivateCavitySameMProbeMean
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM

noncomputable def c4GraphMean (n D : ℝ) : ℝ := n*D/2
noncomputable def c4GraphWedges (n D V : ℝ) : ℝ := (n*(D^2-D)+V)/2
noncomputable def c4GraphDisjoint (n D V : ℝ) : ℝ :=
  c4GraphMean n D*(c4GraphMean n D-1)/2-c4GraphWedges n D V
noncomputable def c4GraphPath3 (n D V Q : ℝ) : ℝ := (D-1)^2*c4GraphMean n D+(D-1)*V+Q/2
noncomputable def c4GraphPath4 (n D V Q R C : ℝ) : ℝ :=
  (D-1)^2*(c4GraphWedges n D V+V)+(D-1)*Q+R-4*C
noncomputable def c4GraphCircles (n : ℝ) : ℝ := n*(n-1)*(n-2)*(n-3)/8

noncomputable def c4GraphRawColor (n p D V Q R C : ℝ) : ℝ :=
  4*(n-4)*C-c4GraphPath4 n D V Q R C
    -(n-4)*p^2*((n-3)*c4GraphWedges n D V-4*c4GraphDisjoint n D V)

noncomputable def c4GraphCenteredCycle (n p D V Q C : ℝ) : ℝ :=
  C-p*c4GraphPath3 n D V Q
    +p^2*((n-3)*c4GraphWedges n D V+2*c4GraphDisjoint n D V)
    -p^3*(n-2)*(n-3)*c4GraphMean n D+p^4*c4GraphCircles n

noncomputable def c4StaticBias (n p D V Q R : ℝ) : ℝ :=
  (D-4*p+1)*Q-R
    +((9/2)*D*p-13*p^2-D+8*p-3/2)*V
    +n*(D^3*p-D^2*p^2/2-6*D*p^3-(7/2)*D^2*p+12*D*p^2+D^2/2-4*D*p+D/2)

theorem c4Graph_cancellation_exact (n D V Q R C : ℝ) (hn : n≠1) :
    let p := D/(n-1)
    c4GraphRawColor n p D V Q R C-4*(n-3)*c4GraphCenteredCycle n p D V Q C =
      c4StaticBias n p D V Q R := by
  have h : n-1 ≠ 0 := sub_ne_zero.mpr hn
  dsimp only
  have hD : (n-1)*(D/(n-1))=D := mul_div_cancel₀ _ h
  generalize D/(n-1)=p at hD ⊢
  rw [←hD]
  unfold c4GraphRawColor c4GraphCenteredCycle c4StaticBias c4GraphPath4 c4GraphPath3
    c4GraphCircles c4GraphDisjoint c4GraphWedges c4GraphMean
  ring

end JSP960.BookPrivateCavity.SameM
