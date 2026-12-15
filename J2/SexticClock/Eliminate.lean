module

public import J2.SexticClock.Overlap

/-! # Eliminate the five coefficients of the companion polynomial -/

@[expose] public section
noncomputable section
namespace J2.SexticClock

section
variable {L : Type*} [CommRing L]

def odd₁ (x : L) : Row L := ⟨-2275,0,3216*x^2+40*x+100⟩
def odd₂ (x : L) : Row L := ⟨37-524*x,299,128*x^3-48*x^2-156*x-440⟩
def odd₃ (x : L) : Row L := ⟨-(262*x)-443,129-262*x,128*x^3+432*x^2+1584*x+6160⟩

def low₁ (x : L) : Row L :=
  ⟨6432*x^2+11344*x+19664,-(4584*x)-6192,
    -(2048*x^4+5376*x^3+18240*x^2+68992*x+295680)⟩

def low₂ (x : L) : Row L :=
  ⟨-(384*x^3)+2400*x^2+4592*x+3520,480*x^2-1272*x-600,
    -(1024*x^4+3456*x^3+12672*x^2+49280*x)⟩

def low₃ (x : L) : Row L :=
  ⟨-(512*x^3+1728*x^2+6336*x+24640),-(256*x^3)+416*x^2+1472*x+5280,0⟩

structure System (x a b c : L) : Prop where
  left : c*(odd₁ x).atPair a b = 0
  middle : c*(odd₂ x).atPair a b = 0
  right : c*(odd₃ x).atPair a b = 0
  aa : (low₁ x).atPair a b = 2275*(a^2+c^2)
  ab : (786*x-296)*a^2+(low₂ x).atPair a b = 897*a*b+(2090-786*x)*c^2
  bb : (1048*x+1772)*a^2+(524*x-960)*a*b+(low₃ x).atPair a b = 273*b^2-(2620*x+75)*c^2

end

variable {K : Type*} [Field K] [CharZero K] {x a b c d e f g h : K}

set_option maxHeartbeats 1800000 in
theorem Equations.eliminate (o : Equations x a b c d e f g h) : System x a b c := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,g₂,g₃,g₄,g₅,g₆⟩ := o
  have hf : f = -4*(4*x+15)/13 := by linear_combination h₁/13
  subst f
  have hg : g = (-65*a+64*x^2+232*x+880)/39 := by linear_combination h₂/9
  subst g
  have hh : h = -2*(-524*a*x-886*a+273*b+256*x^3+864*x^2+3168*x+12320)/195 := by
    linear_combination h₃/5
  subst h
  have hd : d = -5*c/3 := by linear_combination g₂/9
  subst d
  have he : e = 2*c*(524*x+15)/195 := by linear_combination g₃/5
  subst e
  constructor
  · simp only [odd₁,Row.atPair]
    linear_combination 195*g₄/2
  · simp only [odd₂,Row.atPair]
    linear_combination -65*g₅/4
  · simp only [odd₃,Row.atPair]
    linear_combination -195*g₆/8
  · simp only [low₁,Row.atPair]
    linear_combination 195*h₄
  · simp only [low₂,Row.atPair]
    linear_combination 195*h₅/4
  · simp only [low₃,Row.atPair]
    linear_combination 195*h₆/4

end J2.SexticClock
