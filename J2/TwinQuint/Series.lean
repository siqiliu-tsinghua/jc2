module

public import J2.TwinQuint.Tail
public import J2.Check.Series
public import J2.Check.Substitute

/-! # Coefficient tables for the two source rows and the four remainder equations -/

@[expose] public section
noncomputable section
namespace J2.TwinQuint
open Polynomial IntegralAxis Check

variable {K : Type*} [Field K] [CharZero K]
    {A B R S L W N : K[X]} {j s u g : K} {σ : ℕ → K}

namespace Rows
open Series

def Xs := slots 0 0
def Gs := slots 1 0
def Ys := slots 2 0
def Rs := slots 3 2
def As := slots 6 10
def Ss := slots 17 2
def Ls := slots 20 5
def Ws := slots 26 4
def Ds := slots 31 4
def Zs := slots 36 7

def Ts := (Xs.prod var).plus Ys
def Us := Gs.diff (var.scalar 3)
def Vs := (((Xs.prod var).scalar 108).plus (Ys.scalar 81)).diff
  (((Xs.prod Gs).scalar 9).plus ((Xs.prod (Xs.prod Xs)).scalar 5))

def bracket (m : ℤ) (f : Series) :=
  ((As.prod f.deriv).scalar 2).diff ((As.deriv.prod f).scalar m)

def responseRow := ((As.prod Us).scalar 4).diff ((bracket 5 Rs).scalar 2)

def discr := ((As.prod (responseRow.plus
    (((Ts.prod Ts).prod As.deriv.deriv).scalar 5))).scalar 2).diff
      (((Ts.prod As.deriv).prod (Ts.prod As.deriv)).scalar 5)

def source := ((((Ts.prod responseRow.deriv).scalar 324).plus
  (((Ts.prod (Ts.prod Ts)).prod As.deriv.deriv.deriv).scalar 540)).plus
    ((As.prod Vs).scalar 60)).diff ((bracket 4 Ss).scalar 810)

def square := As.diff ((Ls.prod Ls).plus Ws)
def normalized := Ws.diff ((slots 30 0).prod Ds)
def remainder :=
  let l₂ := Ls.prod Ls
  let d₂ := Ds.prod Ds
  ((((Ls.prod l₂).prod Zs).diff ((l₂.prod (Ds.prod d₂)).scalar 8)).plus
    ((slots 30 0).prod (d₂.prod d₂)))

def range (f : Series) (a b : ℕ) := (List.range (b+1-a)).map fun i => f (a+i)
def base : List Sum :=
  [minus (As 10) [(1,1)],Rs 1,minus (Ls 5) [(1,1)]] ++
    range discr 11 21 ++ range source 5 11 ++ range square 0 10
def extra := range normalized 0 4 ++ range remainder 11 22

end Rows

open Rows

structure Recorded (σ : ℕ → K) (A R S L W N : K[X]) (s g u : K) : Prop where
  x : ModelsCoeffs σ Xs (C s)
  center : ModelsCoeffs σ Gs (C g)
  shift : ModelsCoeffs σ Ys (C u)
  r : ModelsCoeffs σ Rs R
  a : ModelsCoeffs σ As A
  b : ModelsCoeffs σ Ss S
  l : ModelsCoeffs σ Ls L
  w : ModelsCoeffs σ Ws W
  μ : ModelsCoeffs σ (.slots 30 0) (C (W.coeff 4))
  delta : ModelsCoeffs σ Ds (quotient W)
  z : ModelsCoeffs σ Zs (last W N)

namespace Recorded

variable (h : Recorded σ A R S L W N s g u)
include h

omit [CharZero K] in
theorem motion : ModelsCoeffs σ Ts (affine s u) :=
  (h.x.prod (.var σ)).plus h.shift

omit [CharZero K] in
theorem linear : ModelsCoeffs σ Us (affine (3*(-1)) g) := by
  have he := h.center.diff ((ModelsCoeffs.var σ).scalar 3)
  norm_num [affine,map_ofNat] at he ⊢
  convert he using 1
  · rfl
  ring

theorem cubic : ModelsCoeffs σ Vs (27*affine (-4*s*(-1)) (stage s u (-1) g)) := by
  have he := (((h.x.prod (.var σ)).scalar 108).plus (h.shift.scalar 81)).diff
    (((h.x.prod h.center).scalar 9).plus ((h.x.prod (h.x.prod h.x)).scalar 5))
  have hs : 27*stage s u (-1) g = 81*u-9*s*g-5*s^3 := by rw [stage];ring
  convert he using 1
  · rfl
  rw [affine,mul_add,show 27*C (stage s u (-1) g) = C (27*stage s u (-1) g) by
    rw [map_mul,map_ofNat],hs]
  norm_num [map_ofNat]
  ring

omit [CharZero K] in
theorem response_ok :
    ModelsCoeffs σ responseRow (response A (affine (3*(-1)) g) R) := by
  have he := ((h.a.prod h.linear).scalar 4).diff (((h.a.prod h.r.deriv).scalar 2).diff
    ((h.a.deriv.prod h.r).scalar 5) |>.scalar 2)
  convert he using 1
  · rfl
  norm_num [response,br,map_ofNat];ring

omit [CharZero K] in
theorem width_ok :
    ModelsCoeffs σ discr (width A (affine s u) (response A (affine (3*(-1)) g) R)) := by
  have ht := h.motion
  have he := ((h.a.prod (h.response_ok.plus
    (((ht.prod ht).prod h.a.deriv.deriv).scalar 5))).scalar 2).diff
      (((ht.prod h.a.deriv).prod (ht.prod h.a.deriv)).scalar 5)
  convert he using 1
  · rfl
  norm_num [width,map_ofNat];ring

theorem source_ok (hc : constraint A (affine s u) (response A (affine (3*(-1)) g) R)
    (affine (-4*s*(-1)) (stage s u (-1) g)) S) :
    ModelsCoeffs σ source 0 := by
  have ht := h.motion
  have he := ((((ht.prod h.response_ok.deriv).scalar 324).plus
    (((ht.prod (ht.prod ht)).prod h.a.deriv.deriv.deriv).scalar 540)).plus
      ((h.a.prod h.cubic).scalar 60)).diff
      ((((h.a.prod h.b.deriv).scalar 2).diff ((h.a.deriv.prod h.b).scalar 4)).scalar 810)
  convert he using 1
  · rfl
  norm_num [constraint,br,map_ofNat] at hc ⊢
  linear_combination 27*hc

end Recorded

end J2.TwinQuint
