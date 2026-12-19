module

public import J2.ThreeEightyFour.QuinticSlots

/-! # The ten integer coefficient identities for the leading root -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Quintic
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {f G : K[X]} {i : ℕ}

omit [IsAlgClosed K]
namespace Slots
open Check SparseForm
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

def row12 : SparseForm :=
  40*u^4*a*c - 25*u^4*d - 40*u^3*b*c - 40*u^3*e - 20*u^2*a^2*c - 20*u^2*a*d + 20*u*a*b^3 +
  60*u*a*b*c + 20*u*a*e + 60*u*b*d + 20*u*h + 10*a^3*b^2 - 10*a^2*d + 5*b^4 + 30*b^2*c +
  20*b*e + 10*c^2 + 5*k

theorem match12 : row12.code = fifth 12 := by decide +kernel

def row13 : SparseForm :=
  -120*u^5*a*c + 60*u^5*d + 80*u^4*b*c + 100*u^4*e - 60*u^3*a^2*c + 160*u^3*a*d + 80*u^2*a*b*c +
  60*u^2*a*e - 160*u^2*b*d - 60*u^2*h + 100*u*a^3*c + 60*u*a^2*d - 20*u*b^4 - 120*u*b^2*c -
  80*u*b*e - 40*u*c^2 - 20*u*k - 40*a^2*b^3 - 160*a^2*b*c - 60*a^2*e - 80*a*b*d - 20*a*h

theorem match13 : row13.code = gap 13 := by decide +kernel

def row15 : SparseForm :=
  240*u^4*a*b*c - 150*u^4*b*d - 240*u^3*b^2*c - 240*u^3*b*e - 60*u^3*c^2 - 120*u^2*a^2*b*c -
  120*u^2*a*b*d + 90*u*a*b^4 + 360*u*a*b^2*c + 120*u*a*b*e + 60*u*a*c^2 + 360*u*b^2*d +
  120*u*b*h + 90*u*c*d + 40*a^3*b^3 - 60*a^2*b*d + 24*b^5 + 180*b^3*c + 120*b^2*e + 120*b*c^2 +
  30*b*k + 30*c*e

theorem match15 : row15.code = high 15 := by decide +kernel

def row16 : SparseForm :=
  -15*u^4*c^2 - 60*u^2*a*c^2 + 30*u^2*c*d - 6*u*b^5 + 60*u*b*c^2 + 30*u*c*e - 15*a^2*b^4 +
  60*a^2*c^2 + 60*a*c*d + 15*d^2

theorem match16 : row16.code = high 16 := by decide +kernel

def row17 : SparseForm :=
  30*u^5*c^2 + 60*u^3*a*c^2 - 150*u^3*c*d - 120*u^2*b*c^2 - 120*u^2*c*e - 90*u*a^2*c^2 +
  60*u*a*c*d + 60*u*d^2 - 6*a*b^5 + 180*a*b*c^2 + 120*a*c*e + 120*b*c*d + 30*c*h + 30*d*e

theorem match17 : row17.code = high 17 := by decide +kernel

def row18 : SparseForm :=
  15*u^6*c^2 + 180*u^4*a*c^2 - 150*u^4*c*d - 120*u^3*b*c^2 - 180*u^3*c*e - 180*u^2*a*c*d +
  60*u^2*d^2 + 240*u*b*c*d + 90*u*c*h + 60*u*d*e - 60*a^3*c^2 - 90*a^2*c*d - b^6 + 90*b^2*c^2 +
  120*b*c*e + 40*c^3 + 30*c*k + 15*e^2

theorem match18 : row18.code = high 18 := by decide +kernel

def row19 : SparseForm :=
  -300*u^5*a*c^2 + 150*u^5*c*d + 180*u^4*b*c^2 + 240*u^4*c*e + 120*u^3*a^2*c^2 + 360*u^3*a*c*d -
  60*u^3*d^2 - 60*u^2*a*c*e - 360*u^2*b*c*d - 120*u^2*c*h - 90*u^2*d*e + 60*u*a^3*c^2 -
  60*u*a^2*c*d - 60*u*a*d^2 - 30*u*b^4*c - 180*u*b^2*c^2 - 120*u*b*c*e - 60*u*c^3 - 30*u*c*k -
  60*a^2*b^3*c - 180*a^2*b*c^2 - 30*a^2*c*e + 60*a*d*e + 60*b*d^2 + 30*d*h

theorem match19 : row19.code = high 19 := by decide +kernel

def row20 : SparseForm :=
  -60*u^5*b*c^2 - 30*u^4*a^2*c^2 + 300*u^4*a*c*d - 150*u^4*d^2 + 120*u^3*a*c*e - 300*u^3*d*e -
  30*u^2*a^2*c*d - 240*u^2*a*d^2 + 30*u^2*b^4*c + 180*u^2*b^2*c^2 + 60*u^2*c^3 - 90*u^2*e^2 +
  60*u*a^2*b^3*c + 180*u*a^2*b*c^2 - 60*u*a^2*c*e + 180*u*b*d^2 + 120*u*d*h - 60*a^3*c*d -
  90*a^2*d^2 - 30*a*b^4*c - 180*a*b^2*c^2 - 60*a*c^3 + 60*a*e^2 + 120*b*d*e + 30*d*k +
  30*e*h

theorem match20 : row20.code = high 20 := by decide +kernel

def row21 : SparseForm :=
  240*u^5*a^2*c^2 - 240*u^5*a*c*d + 60*u^5*d^2 - 180*u^4*a*b*c^2 - 120*u^4*a*c*e + 120*u^4*b*c*d +
  60*u^4*d*e - 300*u^3*a^3*c^2 - 180*u^3*a^2*c*d + 180*u^3*a*d^2 - 60*u^3*e^2 + 180*u^2*a^2*b*c^2 +
  300*u^2*a^2*c*e + 360*u^2*a*b*c*d + 60*u^2*a*c*h - 180*u^2*b*d^2 - 30*u^2*d*h + 90*u*a^4*c^2 +
  240*u*a^3*c*d + 60*u*a^2*d^2 + 30*u*a*b^4*c + 180*u*a*b^2*c^2 + 60*u*a*c^3 - 60*u*a*e^2 -
  30*u*b^4*d - 180*u*b^2*c*d - 60*u*c^2*d + 60*u*e*h - 60*a^3*b*c^2 - 120*a^3*c*e - 60*a^2*b^3*d -
  360*a^2*b*c*d - 30*a^2*c*h - 240*a^2*d*e - 180*a*b*d^2 - 60*a*d*h - 6*b^5*c - 60*b^3*c^2 -
  60*b*c^3 + 60*b*e^2 + 30*e*k

theorem match21 : row21.code = high 21 := by decide +kernel

def row22 : SparseForm :=
  360*u^6*a^2*c^2 - 360*u^6*a*c*d + 90*u^6*d^2 - 720*u^5*a*c*e + 360*u^5*d*e - 120*u^4*a^3*c^2 -
  780*u^4*a^2*c*d + 420*u^4*a*d^2 - 90*u^4*b^2*c^2 + 120*u^4*b*c*e - 60*u^4*c^3 + 345*u^4*e^2 -
  180*u^3*a^2*b*c^2 + 60*u^3*a^2*c*e + 360*u^3*a*b*c*d + 240*u^3*a*c*h + 840*u^3*a*d*e -
  60*u^3*b*d^2 - 120*u^3*d*h - 165*u^2*a^4*c^2 + 120*u^2*a^3*c*d + 510*u^2*a^2*d^2 +
  180*u^2*a*b^2*c^2 + 360*u^2*a*b*c*e + 120*u^2*a*c^3 + 60*u^2*a*c*k + 60*u^2*a*e^2 +
  180*u^2*b^2*c*d - 360*u^2*b*d*e + 120*u^2*c^2*d - 30*u^2*d*k - 240*u^2*e*h + 120*u*a^3*b*c^2 +
  240*u*a^3*c*e - 120*u*a^2*c*h + 120*u*a^2*d*e - 360*u*a*b*d^2 - 240*u*a*d*h + 6*u*b^5*c -
  30*u*b^4*e + 60*u*b^3*c^2 - 180*u*b^2*c*e + 60*u*b*c^3 - 180*u*b*e^2 - 60*u*c^2*e -
  60*u*e*k + 60*a^5*c^2 + 210*a^4*c*d + 180*a^3*d^2 - 60*a^2*b^3*e - 90*a^2*b^2*c^2 -
  360*a^2*b*c*e - 60*a^2*c^3 - 30*a^2*c*k - 90*a^2*e^2 - 30*a*b^4*d - 360*a*b^2*c*d -
  360*a*b*d*e - 180*a*c^2*d - 60*a*d*k - 90*b^2*d^2 - 60*c*d^2 + 15*h^2

theorem match22 : row22.code = high 22 := by decide +kernel

end Slots

end J2.ThreeEightyFour.Quintic
