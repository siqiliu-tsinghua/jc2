module

public import J2.TwinFour.Evaluate

/-! # The two ramified sheets at fixed second coordinate -/

@[expose] public section
noncomputable section
namespace J2.TwinFour
open Polynomial Residue TwoRoots

variable {K : Type*} [Field K] {P Q T U V W A B L M N : Plane K}
    {a b s t c d e l p r J : K} {f g h G : K[X]} {i j k m n : ℕ}
    {σ τ : Plane K →+* RatPlane K}

namespace Atlas
variable (q : Atlas K)

def inner := MvPolynomial.C q.a+MvPolynomial.C q.t*x K+x K^2*y K
def heavy := q.probe 2 q.inner

def unit := q.outer 2 q.inner

def change :=
  MvPolynomial.C q.gap*(MvPolynomial.C q.t^2+2*MvPolynomial.C q.a*y K+
    2*MvPolynomial.C q.t*x K*y K+x K^2*y K^2)+
  q.inner^2*(MvPolynomial.C q.off+x K*q.inner)-MvPolynomial.C q.drift*(MvPolynomial.C q.t+x K*y K)

theorem centered : q.inner^2*q.unit-MvPolynomial.C q.drift*x K*q.inner-MvPolynomial.C q.left =
    x K^2*q.change := by
  simp only [unit,outer,inner,change,left,drift,map_mul,map_pow,map_ofNat]
  ring

theorem heavy_Z : embed K (x K)*q.heavy q.Z = embed K (q.inner*q.unit) := by
  rw [Z,map_mul,heavy,q.probe_u,unit,map_mul,← q.probe_v]
  ring

theorem heavy_R : embed K (x K)^2*q.heavy q.R =
    embed K (MvPolynomial.C q.right*x K^3*q.inner-MvPolynomial.C q.left*q.unit) := by
  have he (c : K) : q.heavy (MvPolynomial.C c) = embed K (MvPolynomial.C c) := at_C _ _ _ _
  rw [R,map_sub,map_mul,map_mul,he,he,heavy,q.probe_u,map_sub,map_mul,map_mul,map_mul,
    map_pow,unit,← q.probe_v]
  ring

theorem heavy_H :
    q.heavy q.H = embed K (q.unit*q.change-MvPolynomial.C q.right*x K*q.inner) := by
  have he (c : K) : q.heavy (MvPolynomial.C c) = embed K (MvPolynomial.C c) := at_C _ _ _ _
  have hu : q.heavy q.u = embed K (x K)*embed K q.inner := q.probe_u 2 _
  have hv : embed K (x K)^2*q.heavy q.v = embed K q.unit := q.probe_v 2 _
  have hc := congrArg (embed K) q.centered
  simp only [map_sub,map_pow,map_mul] at hc
  simp only [H,Z,map_sub,map_mul,map_pow,hu,he]
  apply mul_left_cancel₀ (pow_ne_zero 2 (sx_ne K))
  linear_combination
    (embed K (x K)^2*q.heavy q.v*embed K q.inner^2 + embed K q.unit*embed K q.inner^2 -
      embed K (MvPolynomial.C q.drift)*embed K (x K)*embed K q.inner -
      embed K (MvPolynomial.C q.left))*hv + embed K q.unit*hc

theorem change_border [CharZero K] :
    (border (q.unit*q.change-MvPolynomial.C q.right*x K*q.inner)).natDegree = 1 := by
  have hh : border (q.unit*q.change-MvPolynomial.C q.right*x K*q.inner) =
      C (2*q.gap^2*q.a)*X+
        C (q.gap*(q.gap*q.t^2+q.a^2*q.off-q.drift*q.t)) := by
    simp [unit,outer,change,inner,map_ofNat]
    ring
  rw [hh,natDegree_add_C,natDegree_C_mul_X _ (mul_ne_zero
    (mul_ne_zero (by norm_num) (pow_ne_zero _ q.gap_ne)) q.an)]

theorem heavy_sheet [CharZero K] : Sheet q.heavy q.Z q.H q.R 2 (-1) := by
  have hh : border q.inner = C q.a := by simp [inner]
  have hv : border q.unit = C q.gap := q.outer_border (by decide) _
  refine ⟨q.probe_C _ _,C q.a*C q.gap,_,mul_ne_zero (C_ne_zero.mpr q.an)
    (C_ne_zero.mpr q.gap_ne),q.change_border,⟨_,by rw [pow_one,q.heavy_Z],
      by rw [map_mul,hh,hv]⟩,⟨_,by rw [pow_zero,one_mul,q.heavy_H],rfl⟩,⟨_,q.heavy_R,?_⟩⟩
  simp only [map_sub,map_mul,map_pow,border_x,border_C,hv,map_neg,map_one,left]
  ring

theorem heavy_sheets [CharZero K] : Sheets q.flip.heavy q.heavy q.Z q.H q.R 2 := by
  have h := q.flip.heavy_sheet
  rw [flip_Z,flip_H,flip_R] at h
  obtain ⟨f,g,hf,hg,hz,hh,T,he,ht⟩ := h.lead
  refine ⟨⟨h.const,f,g,hf,hg,hz,hh,-T,?_,?_⟩,q.heavy_sheet⟩
  · rw [map_neg,mul_neg] at he
    rw [map_neg,← he,neg_neg]
  rw [map_neg,ht,map_neg,neg_mul,neg_neg]

theorem heavy_limit (hp : Bound ordinary P (↑(18*n:ℕ)))
    (hs : Bound (inward 3 2) (frame q.z q.l P) (-((3:ℤ)*↑(9*n:ℕ))))
    (hh : Parabolic.Close (Cluster.focus 3 2 (9*n) (frame q.z q.l P)) n q.a q.t) :
    Limited n (q.heavy (back (18*n) P)) := by
  let U := Cluster.focus 3 2 (9*n) (frame q.z q.l P)
  let V := Parabolic.near q.a q.t U
  have he : zoom 3 2 (frame q.z q.l P) = x K^(3*(9*n))*U := by
    simpa only [U,Cluster.focus,Nat.cast_mul,Nat.cast_ofNat] using
      zoom_eq (a := 3) (b := 2) (m := 3*(9*n)) (P := frame q.z q.l P) (by
        push_cast at hs ⊢;exact hs)
  have hv : Bound (inward 2 1) V (-↑(8*n:ℕ)) := by
    rw [Nat.cast_mul,Nat.cast_ofNat]
    exact hh.low
  have ht : subst (x K) q.inner U = zoom 2 1 V := by
    simp only [V,zoom,Parabolic.near,subst_subst,map_add,map_mul,subst_x,subst_y,subst_C,pow_one]
    rw [inner,add_comm (x K^2*y K),add_right_comm]
  have hw := zoom_eq (a := 2) (b := 1) hv
  have hk : subst (x K) q.inner (zoom (2+1) 2 (frame q.z q.l P)) =
      x K^(3*(9*n)+8*n)*reindex (inward 2 1) (-↑(8*n:ℕ)) 1 V := by
    rw [he,map_mul,map_pow,subst_x,ht,hw,pow_add,mul_assoc,Nat.cast_ofNat,Nat.cast_one]
  exact ⟨_,_,q.probe_value hp hk (by omega),rfl⟩

structure Sector (P Q : Plane K) (f : K[X]) (J : K) : Prop extends
    Poles.Face 2 3 18 5 18 P Q f J where
  first_root : f.rootMultiplicity q.z = 9
  second_root : f.rootMultiplicity q.w = 9
  hp : Bound ordinary P 36
  hq : Bound ordinary Q 54
  site : Site (frame q.z q.l P) (frame q.z q.l Q) q.a q.t

variable {q}

theorem Sector.heavy_first (h : q.Sector P Q f J) : Limited 2 (q.heavy (back 36 P)) :=
  q.heavy_limit (n := 2) h.hp h.site.tie.first h.site.hp

theorem Sector.heavy_second (h : q.Sector P Q f J) : Limited 3 (q.heavy (back 54 Q)) :=
  q.heavy_limit (n := 3) h.hq h.site.tie.second h.site.hq

theorem sectors {w : K} (h : Matched P Q f J w l r a b t s) :
    ∃ q : Atlas K, q.Sector P Q f J ∧ q.flip.Sector P Q f J := by
  let q : Atlas K := ⟨0,w,l,r,a,b,t,s,h.wn.symm,h.atZero.an,h.atOther.an,h.shifts⟩
  exact ⟨q,⟨h.toFace,h.zero,h.other,h.left_bound,h.right_bound,h.atZero⟩,
    ⟨h.toFace,h.other,h.zero,h.left_bound,h.right_bound,h.atOther⟩⟩

theorem degrees [CharZero K] (h : q.Sector P Q f J) (h' : q.flip.Sector P Q f J)
    (hp : back 36 P = form q.Z q.H q.R U V) (hq : back 54 Q = form q.Z q.H q.R A B) :
    (Bound (axis 0) U 2 ∧ Bound (axis 0) V 0) ∧
    (Bound (axis 0) A 3 ∧ Bound (axis 0) B 1) := by
  have hu := h.heavy_first
  have hv := h'.heavy_first
  have ha := h.heavy_second
  have hb := h'.heavy_second
  rw [hp] at hu hv
  rw [hq] at ha hb
  exact ⟨q.heavy_sheets.bound (n := 0) hv hu,q.heavy_sheets.bound (n := 1) hb ha⟩

end Atlas

end J2.TwinFour
