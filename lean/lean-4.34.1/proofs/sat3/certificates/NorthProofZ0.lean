module

public import NorthZView
@[expose] public section
set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false
namespace NorthCert.Kernel
open RayMom
theorem stepZ0 : agree 0 1 := leaf_agree (by decide +kernel)
theorem stepZ1 : agree 1 2 := leaf_agree (by decide +kernel)
theorem stepZ2 : agree 2 3 := leaf_agree (by decide +kernel)
theorem stepZ3 : agree 3 4 := leaf_agree (by decide +kernel)
theorem stepZ4 : agree 4 5 := leaf_agree (by decide +kernel)
theorem stepZ5 : agree 5 6 := leaf_agree (by decide +kernel)
theorem stepZ6 : agree 6 7 := leaf_agree (by decide +kernel)
theorem stepZ7 : agree 7 8 := leaf_agree (by decide +kernel)
theorem stepZ8 : agree 8 9 := leaf_agree (by decide +kernel)
theorem stepZ9 : agree 9 10 := leaf_agree (by decide +kernel)
theorem stepZ10 : agree 10 11 := leaf_agree (by decide +kernel)
theorem stepZ11 : agree 11 12 := leaf_agree (by decide +kernel)
theorem stepZ12 : agree 12 13 := leaf_agree (by decide +kernel)
theorem stepZ13 : agree 13 14 := leaf_agree (by decide +kernel)
theorem stepZ14 : agree 14 15 := leaf_agree (by decide +kernel)
theorem stepZ15 : agree 15 16 := leaf_agree (by decide +kernel)
theorem stepZ16 : agree 16 17 := leaf_agree (by decide +kernel)
theorem stepZ17 : agree 17 18 := leaf_agree (by decide +kernel)
theorem stepZ18 : agree 18 19 := leaf_agree (by decide +kernel)
theorem stepZ19 : agree 19 20 := leaf_agree (by decide +kernel)
theorem blockZ0 : agree 0 20 := (join_agree (join_agree (join_agree (join_agree stepZ0 stepZ1) (join_agree stepZ2 (join_agree stepZ3 stepZ4))) (join_agree (join_agree stepZ5 stepZ6) (join_agree stepZ7 (join_agree stepZ8 stepZ9)))) (join_agree (join_agree (join_agree stepZ10 stepZ11) (join_agree stepZ12 (join_agree stepZ13 stepZ14))) (join_agree (join_agree stepZ15 stepZ16) (join_agree stepZ17 (join_agree stepZ18 stepZ19)))))
#print axioms blockZ0
end NorthCert.Kernel
