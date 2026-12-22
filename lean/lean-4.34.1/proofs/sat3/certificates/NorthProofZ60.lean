module

public import NorthZView
@[expose] public section
set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false
namespace NorthCert.Kernel
open RayMom
theorem stepZ60 : agree 60 61 := leaf_agree (by decide +kernel)
theorem stepZ61 : agree 61 62 := leaf_agree (by decide +kernel)
theorem stepZ62 : agree 62 63 := leaf_agree (by decide +kernel)
theorem stepZ63 : agree 63 64 := leaf_agree (by decide +kernel)
theorem stepZ64 : agree 64 65 := leaf_agree (by decide +kernel)
theorem stepZ65 : agree 65 66 := leaf_agree (by decide +kernel)
theorem stepZ66 : agree 66 67 := leaf_agree (by decide +kernel)
theorem stepZ67 : agree 67 68 := leaf_agree (by decide +kernel)
theorem stepZ68 : agree 68 69 := leaf_agree (by decide +kernel)
theorem stepZ69 : agree 69 70 := leaf_agree (by decide +kernel)
theorem stepZ70 : agree 70 71 := leaf_agree (by decide +kernel)
theorem stepZ71 : agree 71 72 := leaf_agree (by decide +kernel)
theorem stepZ72 : agree 72 73 := leaf_agree (by decide +kernel)
theorem stepZ73 : agree 73 74 := leaf_agree (by decide +kernel)
theorem stepZ74 : agree 74 75 := leaf_agree (by decide +kernel)
theorem stepZ75 : agree 75 76 := leaf_agree (by decide +kernel)
theorem stepZ76 : agree 76 77 := leaf_agree (by decide +kernel)
theorem stepZ77 : agree 77 78 := leaf_agree (by decide +kernel)
theorem stepZ78 : agree 78 79 := leaf_agree (by decide +kernel)
theorem stepZ79 : agree 79 80 := leaf_agree (by decide +kernel)
theorem blockZ3 : agree 60 80 := (join_agree (join_agree (join_agree (join_agree stepZ60 stepZ61) (join_agree stepZ62 (join_agree stepZ63 stepZ64))) (join_agree (join_agree stepZ65 stepZ66) (join_agree stepZ67 (join_agree stepZ68 stepZ69)))) (join_agree (join_agree (join_agree stepZ70 stepZ71) (join_agree stepZ72 (join_agree stepZ73 stepZ74))) (join_agree (join_agree stepZ75 stepZ76) (join_agree stepZ77 (join_agree stepZ78 stepZ79)))))
#print axioms blockZ3
end NorthCert.Kernel
