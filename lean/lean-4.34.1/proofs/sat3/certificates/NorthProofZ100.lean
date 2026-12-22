module

public import NorthZView
@[expose] public section
set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false
namespace NorthCert.Kernel
open RayMom
theorem stepZ100 : agree 100 101 := leaf_agree (by decide +kernel)
theorem stepZ101 : agree 101 102 := leaf_agree (by decide +kernel)
theorem stepZ102 : agree 102 103 := leaf_agree (by decide +kernel)
theorem stepZ103 : agree 103 104 := leaf_agree (by decide +kernel)
theorem stepZ104 : agree 104 105 := leaf_agree (by decide +kernel)
theorem stepZ105 : agree 105 106 := leaf_agree (by decide +kernel)
theorem stepZ106 : agree 106 107 := leaf_agree (by decide +kernel)
theorem stepZ107 : agree 107 108 := leaf_agree (by decide +kernel)
theorem stepZ108 : agree 108 109 := leaf_agree (by decide +kernel)
theorem stepZ109 : agree 109 110 := leaf_agree (by decide +kernel)
theorem stepZ110 : agree 110 111 := leaf_agree (by decide +kernel)
theorem stepZ111 : agree 111 112 := leaf_agree (by decide +kernel)
theorem stepZ112 : agree 112 113 := leaf_agree (by decide +kernel)
theorem stepZ113 : agree 113 114 := leaf_agree (by decide +kernel)
theorem stepZ114 : agree 114 115 := leaf_agree (by decide +kernel)
theorem stepZ115 : agree 115 116 := leaf_agree (by decide +kernel)
theorem stepZ116 : agree 116 117 := leaf_agree (by decide +kernel)
theorem stepZ117 : agree 117 118 := leaf_agree (by decide +kernel)
theorem stepZ118 : agree 118 119 := leaf_agree (by decide +kernel)
theorem stepZ119 : agree 119 120 := leaf_agree (by decide +kernel)
theorem blockZ5 : agree 100 120 := (join_agree (join_agree (join_agree (join_agree stepZ100 stepZ101) (join_agree stepZ102 (join_agree stepZ103 stepZ104))) (join_agree (join_agree stepZ105 stepZ106) (join_agree stepZ107 (join_agree stepZ108 stepZ109)))) (join_agree (join_agree (join_agree stepZ110 stepZ111) (join_agree stepZ112 (join_agree stepZ113 stepZ114))) (join_agree (join_agree stepZ115 stepZ116) (join_agree stepZ117 (join_agree stepZ118 stepZ119)))))
#print axioms blockZ5
end NorthCert.Kernel
