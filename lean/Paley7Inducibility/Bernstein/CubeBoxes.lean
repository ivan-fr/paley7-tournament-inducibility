module

public import Paley7Inducibility.Bernstein.Engine

@[expose] public section

/-! # Contraction Cubes: [0, 1/6]^6 and [0, 1/8]^6 (2 Boxes) -/

namespace Paley7Inducibility.Bernstein

def cube6Box : BoxSpec := { K := 6, A0 := 0, B0 := 6, A1 := 5, B1 := 6, A2 := 5, B2 := 6, A3 := 0, B3 := 1, A4 := 5, B4 := 6, A5 := 0, B5 := 1, A6 := 0, B6 := 1 }
theorem cube6_ok : checkCubeBox cube6Box 57 2040 520 = true := by decide +kernel

def cube8Box : BoxSpec := { K := 8, A0 := 0, B0 := 8, A1 := 7, B1 := 8, A2 := 7, B2 := 8, A3 := 0, B3 := 1, A4 := 7, B4 := 8, A5 := 0, B5 := 1, A6 := 0, B6 := 1 }
theorem cube8_ok : checkCubeBox cube8Box 66 2150 500 = true := by decide +kernel

def cube10Box : BoxSpec := { K := 10, A0 := 0, B0 := 10, A1 := 9, B1 := 10, A2 := 9, B2 := 10, A3 := 0, B3 := 1, A4 := 9, B4 := 10, A5 := 0, B5 := 1, A6 := 0, B6 := 1 }
theorem cube10_ok : checkCubeBox cube10Box 72 2200 500 = true := by decide +kernel

end Paley7Inducibility.Bernstein

end
