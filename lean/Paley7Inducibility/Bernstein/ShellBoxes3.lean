module

public import Paley7Inducibility.Bernstein.Engine

@[expose] public section

/-! # Inner Shells: [1/6, 1/4] on V and [1/8, 1/4] on A (2 Boxes) -/

namespace Paley7Inducibility.Bernstein

def shell16_14VBox : BoxSpec := { K := 12, A0 := 0, B0 := 12, A1 := 9, B1 := 10, A2 := 9, B2 := 12, A3 := 0, B3 := 3, A4 := 9, B4 := 12, A5 := 0, B5 := 3, A6 := 0, B6 := 3 }
theorem shell16_14V_ok : checkShellVBox shell16_14VBox = true := by decide +kernel

def shell18_14ABox : BoxSpec := { K := 8, A0 := 0, B0 := 8, A1 := 6, B1 := 7, A2 := 6, B2 := 8, A3 := 0, B3 := 2, A4 := 6, B4 := 8, A5 := 0, B5 := 2, A6 := 0, B6 := 2 }
theorem shell18_14A_ok : checkShellABox shell18_14ABox = true := by decide +kernel

def shell110_18ABox : BoxSpec := { K := 40, A0 := 0, B0 := 40, A1 := 35, B1 := 36, A2 := 35, B2 := 40, A3 := 0, B3 := 5, A4 := 35, B4 := 40, A5 := 0, B5 := 5, A6 := 0, B6 := 5 }
theorem shell110_18A_ok : checkShellA10Box shell110_18ABox = true := by decide +kernel

end Paley7Inducibility.Bernstein

end
