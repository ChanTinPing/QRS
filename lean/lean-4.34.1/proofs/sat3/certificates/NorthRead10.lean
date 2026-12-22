module

public import NorthKernelNat
public import NorthZView
public import NorthBlock10
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false
open Response.SATSign.Middle.NorthFinite
namespace NorthCert.Kernel
namespace Read10
def part0 : List ℕ := [Block10.z320]
theorem hit0 : allRows (fastLower (coeff 2) (coeff 0) zView) 320 part0 := by decide +kernel
def part1 : List ℕ := [Block10.z321]
theorem hit1 : allRows (fastLower (coeff 2) (coeff 0) zView) 321 part1 := by decide +kernel
def part2 : List ℕ := [Block10.z322]
theorem hit2 : allRows (fastLower (coeff 2) (coeff 0) zView) 322 part2 := by decide +kernel
def part3 : List ℕ := [Block10.z323]
theorem hit3 : allRows (fastLower (coeff 2) (coeff 0) zView) 323 part3 := by decide +kernel
def part4 : List ℕ := [Block10.z324]
theorem hit4 : allRows (fastLower (coeff 2) (coeff 0) zView) 324 part4 := by decide +kernel
def part5 : List ℕ := [Block10.z325]
theorem hit5 : allRows (fastLower (coeff 2) (coeff 0) zView) 325 part5 := by decide +kernel
def part6 : List ℕ := [Block10.z326]
theorem hit6 : allRows (fastLower (coeff 2) (coeff 0) zView) 326 part6 := by decide +kernel
def part7 : List ℕ := [Block10.z327]
theorem hit7 : allRows (fastLower (coeff 2) (coeff 0) zView) 327 part7 := by decide +kernel
def part8 : List ℕ := [Block10.z328]
theorem hit8 : allRows (fastLower (coeff 2) (coeff 0) zView) 328 part8 := by decide +kernel
def part9 : List ℕ := [Block10.z329]
theorem hit9 : allRows (fastLower (coeff 2) (coeff 0) zView) 329 part9 := by decide +kernel
def part10 : List ℕ := [Block10.z330]
theorem hit10 : allRows (fastLower (coeff 2) (coeff 0) zView) 330 part10 := by decide +kernel
def part11 : List ℕ := [Block10.z331]
theorem hit11 : allRows (fastLower (coeff 2) (coeff 0) zView) 331 part11 := by decide +kernel
def part12 : List ℕ := [Block10.z332]
theorem hit12 : allRows (fastLower (coeff 2) (coeff 0) zView) 332 part12 := by decide +kernel
def part13 : List ℕ := [Block10.z333]
theorem hit13 : allRows (fastLower (coeff 2) (coeff 0) zView) 333 part13 := by decide +kernel
def part14 : List ℕ := [Block10.z334]
theorem hit14 : allRows (fastLower (coeff 2) (coeff 0) zView) 334 part14 := by decide +kernel
def part15 : List ℕ := [Block10.z335]
theorem hit15 : allRows (fastLower (coeff 2) (coeff 0) zView) 335 part15 := by decide +kernel
def part16 : List ℕ := [Block10.z336]
theorem hit16 : allRows (fastLower (coeff 2) (coeff 0) zView) 336 part16 := by decide +kernel
def part17 : List ℕ := [Block10.z337]
theorem hit17 : allRows (fastLower (coeff 2) (coeff 0) zView) 337 part17 := by decide +kernel
def part18 : List ℕ := [Block10.z338]
theorem hit18 : allRows (fastLower (coeff 2) (coeff 0) zView) 338 part18 := by decide +kernel
def part19 : List ℕ := [Block10.z339]
theorem hit19 : allRows (fastLower (coeff 2) (coeff 0) zView) 339 part19 := by decide +kernel
def part20 : List ℕ := [Block10.z340]
theorem hit20 : allRows (fastLower (coeff 2) (coeff 0) zView) 340 part20 := by decide +kernel
def part21 : List ℕ := [Block10.z341]
theorem hit21 : allRows (fastLower (coeff 2) (coeff 0) zView) 341 part21 := by decide +kernel
def part22 : List ℕ := [Block10.z342]
theorem hit22 : allRows (fastLower (coeff 2) (coeff 0) zView) 342 part22 := by decide +kernel
def part23 : List ℕ := [Block10.z343]
theorem hit23 : allRows (fastLower (coeff 2) (coeff 0) zView) 343 part23 := by decide +kernel
def part24 : List ℕ := [Block10.z344]
theorem hit24 : allRows (fastLower (coeff 2) (coeff 0) zView) 344 part24 := by decide +kernel
def part25 : List ℕ := [Block10.z345]
theorem hit25 : allRows (fastLower (coeff 2) (coeff 0) zView) 345 part25 := by decide +kernel
def part26 : List ℕ := [Block10.z346]
theorem hit26 : allRows (fastLower (coeff 2) (coeff 0) zView) 346 part26 := by decide +kernel
def part27 : List ℕ := [Block10.z347]
theorem hit27 : allRows (fastLower (coeff 2) (coeff 0) zView) 347 part27 := by decide +kernel
def part28 : List ℕ := [Block10.z348]
theorem hit28 : allRows (fastLower (coeff 2) (coeff 0) zView) 348 part28 := by decide +kernel
def part29 : List ℕ := [Block10.z349]
theorem hit29 : allRows (fastLower (coeff 2) (coeff 0) zView) 349 part29 := by decide +kernel
def part30 : List ℕ := [Block10.z350]
theorem hit30 : allRows (fastLower (coeff 2) (coeff 0) zView) 350 part30 := by decide +kernel
def part31 : List ℕ := [Block10.z351]
theorem hit31 : allRows (fastLower (coeff 2) (coeff 0) zView) 351 part31 := by decide +kernel
def tail32 : List ℕ := []
theorem ok32 : allRows (fastLower (coeff 2) (coeff 0) zView) 352 tail32 := rfl
def tail31 : List ℕ := part31 ++ tail32
theorem ok31 : allRows (fastLower (coeff 2) (coeff 0) zView) 351 tail31 := allRows_append hit31 ok32 rfl
def tail30 : List ℕ := part30 ++ tail31
theorem ok30 : allRows (fastLower (coeff 2) (coeff 0) zView) 350 tail30 := allRows_append hit30 ok31 rfl
def tail29 : List ℕ := part29 ++ tail30
theorem ok29 : allRows (fastLower (coeff 2) (coeff 0) zView) 349 tail29 := allRows_append hit29 ok30 rfl
def tail28 : List ℕ := part28 ++ tail29
theorem ok28 : allRows (fastLower (coeff 2) (coeff 0) zView) 348 tail28 := allRows_append hit28 ok29 rfl
def tail27 : List ℕ := part27 ++ tail28
theorem ok27 : allRows (fastLower (coeff 2) (coeff 0) zView) 347 tail27 := allRows_append hit27 ok28 rfl
def tail26 : List ℕ := part26 ++ tail27
theorem ok26 : allRows (fastLower (coeff 2) (coeff 0) zView) 346 tail26 := allRows_append hit26 ok27 rfl
def tail25 : List ℕ := part25 ++ tail26
theorem ok25 : allRows (fastLower (coeff 2) (coeff 0) zView) 345 tail25 := allRows_append hit25 ok26 rfl
def tail24 : List ℕ := part24 ++ tail25
theorem ok24 : allRows (fastLower (coeff 2) (coeff 0) zView) 344 tail24 := allRows_append hit24 ok25 rfl
def tail23 : List ℕ := part23 ++ tail24
theorem ok23 : allRows (fastLower (coeff 2) (coeff 0) zView) 343 tail23 := allRows_append hit23 ok24 rfl
def tail22 : List ℕ := part22 ++ tail23
theorem ok22 : allRows (fastLower (coeff 2) (coeff 0) zView) 342 tail22 := allRows_append hit22 ok23 rfl
def tail21 : List ℕ := part21 ++ tail22
theorem ok21 : allRows (fastLower (coeff 2) (coeff 0) zView) 341 tail21 := allRows_append hit21 ok22 rfl
def tail20 : List ℕ := part20 ++ tail21
theorem ok20 : allRows (fastLower (coeff 2) (coeff 0) zView) 340 tail20 := allRows_append hit20 ok21 rfl
def tail19 : List ℕ := part19 ++ tail20
theorem ok19 : allRows (fastLower (coeff 2) (coeff 0) zView) 339 tail19 := allRows_append hit19 ok20 rfl
def tail18 : List ℕ := part18 ++ tail19
theorem ok18 : allRows (fastLower (coeff 2) (coeff 0) zView) 338 tail18 := allRows_append hit18 ok19 rfl
def tail17 : List ℕ := part17 ++ tail18
theorem ok17 : allRows (fastLower (coeff 2) (coeff 0) zView) 337 tail17 := allRows_append hit17 ok18 rfl
def tail16 : List ℕ := part16 ++ tail17
theorem ok16 : allRows (fastLower (coeff 2) (coeff 0) zView) 336 tail16 := allRows_append hit16 ok17 rfl
def tail15 : List ℕ := part15 ++ tail16
theorem ok15 : allRows (fastLower (coeff 2) (coeff 0) zView) 335 tail15 := allRows_append hit15 ok16 rfl
def tail14 : List ℕ := part14 ++ tail15
theorem ok14 : allRows (fastLower (coeff 2) (coeff 0) zView) 334 tail14 := allRows_append hit14 ok15 rfl
def tail13 : List ℕ := part13 ++ tail14
theorem ok13 : allRows (fastLower (coeff 2) (coeff 0) zView) 333 tail13 := allRows_append hit13 ok14 rfl
def tail12 : List ℕ := part12 ++ tail13
theorem ok12 : allRows (fastLower (coeff 2) (coeff 0) zView) 332 tail12 := allRows_append hit12 ok13 rfl
def tail11 : List ℕ := part11 ++ tail12
theorem ok11 : allRows (fastLower (coeff 2) (coeff 0) zView) 331 tail11 := allRows_append hit11 ok12 rfl
def tail10 : List ℕ := part10 ++ tail11
theorem ok10 : allRows (fastLower (coeff 2) (coeff 0) zView) 330 tail10 := allRows_append hit10 ok11 rfl
def tail9 : List ℕ := part9 ++ tail10
theorem ok9 : allRows (fastLower (coeff 2) (coeff 0) zView) 329 tail9 := allRows_append hit9 ok10 rfl
def tail8 : List ℕ := part8 ++ tail9
theorem ok8 : allRows (fastLower (coeff 2) (coeff 0) zView) 328 tail8 := allRows_append hit8 ok9 rfl
def tail7 : List ℕ := part7 ++ tail8
theorem ok7 : allRows (fastLower (coeff 2) (coeff 0) zView) 327 tail7 := allRows_append hit7 ok8 rfl
def tail6 : List ℕ := part6 ++ tail7
theorem ok6 : allRows (fastLower (coeff 2) (coeff 0) zView) 326 tail6 := allRows_append hit6 ok7 rfl
def tail5 : List ℕ := part5 ++ tail6
theorem ok5 : allRows (fastLower (coeff 2) (coeff 0) zView) 325 tail5 := allRows_append hit5 ok6 rfl
def tail4 : List ℕ := part4 ++ tail5
theorem ok4 : allRows (fastLower (coeff 2) (coeff 0) zView) 324 tail4 := allRows_append hit4 ok5 rfl
def tail3 : List ℕ := part3 ++ tail4
theorem ok3 : allRows (fastLower (coeff 2) (coeff 0) zView) 323 tail3 := allRows_append hit3 ok4 rfl
def tail2 : List ℕ := part2 ++ tail3
theorem ok2 : allRows (fastLower (coeff 2) (coeff 0) zView) 322 tail2 := allRows_append hit2 ok3 rfl
def tail1 : List ℕ := part1 ++ tail2
theorem ok1 : allRows (fastLower (coeff 2) (coeff 0) zView) 321 tail1 := allRows_append hit1 ok2 rfl
def tail0 : List ℕ := part0 ++ tail1
theorem ok0 : allRows (fastLower (coeff 2) (coeff 0) zView) 320 tail0 := allRows_append hit0 ok1 rfl
theorem ok : allRows (fastLower (coeff 2) (coeff 0) zView) 320 Block10.rows := ok0
#print axioms ok
end Read10
end NorthCert.Kernel
