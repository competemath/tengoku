import P.G
import P.H
open P in
theorem i1 : double 1 + triple 1 = 5 := by decide
theorem i2 : P.origin.y = 0 := by rfl
theorem i3 : P.triple 0 = 0 := by simp
example : P.Pt := { x := 1, y := 2 }
theorem i4 (h : x = 1) : x + 0 = 1 := by simpa using h
