module

public import J2.ThreeEightyFour.AtlasLight
import J2.Double.Normalize
import J2.Sixfold.Shift

/-! # The common data on the last three configurations -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open Polynomial Residue Cover Cluster Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V R G W : Plane K} {f L : K[X]} {a b c J z w v : K} {i j k m n r s : ℕ}

def seed (z v : K) : K[X] := X^2*((X-C z)^4*(X-C v)^2)

def bud (z v : K) : K[X] := (seed z v).comp (X+C z)

def fold (a b c z w : K) (R : Plane K) := subst (x K) (quint a b c z w) R

structure Frame (R G S : Plane K) (a b c z v w d J : K) : Prop where
  an : a ≠ 0
  bn : b ≠ 0
  zn : z ≠ 0
  vn : v ≠ 0
  diff : z ≠ v
  dn : d ≠ 0
  jn : J ≠ 0
  left : Bound (inward 4 1) R (-16)
  right : Bound (inward 4 1) G (-24)
  far : Light R G v
  edge : border R = seed z v^2
  mate : border G = seed z v^3
  equation : localJac 16 24 R G = MvPolynomial.C J*x K^33*y K
  small : Bound (dir 1 1) (fold a b c z w R) 16
  large : Bound (dir 1 1) (fold a b c z w G) 24
  first : RayData (fold a b c z w R) 2 d
  second : RayData (fold a b c z w G) 3 d
  root : Bound (dir 1 1) S 8
  start : border S = bud z v
  square : x K^9 ∣ fold a b c z w R - S^2

omit [CharZero K] [IsAlgClosed K] in
theorem scaled_disk {E : ℕ} (ho : onDisk R = y K^E*P) (α : K) :
    onDisk (MvPolynomial.C α*R) = y K^E*(MvPolynomial.C α*P) := by
  unfold onDisk at *
  rw [map_mul,subst_C,ho,mul_left_comm]

omit [CharZero K] [IsAlgClosed K] in
theorem folded_scale (a b c z w α : K) (P : Plane K) :
    fold a b c z w (MvPolynomial.C α*P) = MvPolynomial.C α*fold a b c z w P := by
  rw [fold,fold,map_mul,subst_C]

theorem Remaining.frame (h : Remaining P Q f a b J) :
    ∃ (R G S : Plane K) (c z v w d J' : K), Frame R G S a b c z v w d J' := by
  obtain ⟨U,V,H,L,g⟩ := h.last_four
  obtain ⟨c,hp,hq⟩ := Sixfold.linear g.path g.tie (by decide)
  obtain ⟨α,β,j,hα,hβ,s⟩ := stage h g
  obtain ⟨z,v,p⟩ := s.places
  obtain ⟨t,d,hd,hs,ht,U',hu,hU⟩ := s.rays p
  have h₁ : Bound (dir 1 1) U 64 := by rw [hp]; exact shifted_level h.left.top a c
  have h₂ : Bound (dir 1 1) V 96 := by rw [hq]; exact shifted_level h.right.top a c
  have ho := disk_recast (E := 16) (m := 64) (k := 48) h₁ g.tie.first (by decide)
  have ho' := disk_recast (E := 24) (m := 96) (k := 72) h₂ g.tie.second (by decide)
  have hp' := scaled_disk ho α
  have hq' := scaled_disk ho' β
  let R := MvPolynomial.C α*recast 64 16 U
  let G := MvPolynomial.C β*recast 96 24 V
  let w := 4*z^2*t
  have hl : Bound (inward 4 1) R (-16) := (recast_axis (m := 64) U).C_mul α
  have hr : Bound (inward 4 1) G (-24) := (recast_axis (m := 96) V).C_mul β
  have hb : border R = (X^2*L)^2 := by
    unfold R
    rw [map_mul,border_C]
    exact disk_root (r := 2) ho s.first s.orbit
  have hm : border G = (X^2*L)^3 := by
    unfold G
    rw [map_mul,border_C]
    exact disk_root (r := 3) ho' s.second s.orbit
  have small : Bound (dir 1 1) (fold a b c (z^4) w R) 16 := by
    unfold R
    rw [folded_scale]
    exact (recast_bound (E := 16) h.an (z^4) w h.left hp g.tie.first).C_mul α
  have large : Bound (dir 1 1) (fold a b c (z^4) w G) 24 := by
    unfold G
    rw [folded_scale]
    exact (recast_bound (E := 24) h.an (z^4) w h.right hq g.tie.second).C_mul β
  obtain ⟨S,hS,hbS,hP⟩ := s.nine_lift p hp' hl hb hu hU
    (a := a) (b := b) (c := c) (w := w) (W := fold a b c (z^4) w R) rfl small
  rw [mother,p.shape] at hS
  rw [p.shape] at hb hm
  refine ⟨R,G,S,c,z^4,v^4,w,4*z^2*d,α*β*J,h.an,h.bn,pow_ne_zero _ p.zn,
    pow_ne_zero _ p.vn,p.diff,mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ p.zn)) hd,
    mul_ne_zero (mul_ne_zero hα hβ) h.face.jn,hl,hr,s.light p hp' hq',hb,hm,?_,small,large,
    disk_lift hs hp' p.zn a b c,disk_lift ht hq' p.zn a b c,hbS,hS,hP⟩
  unfold R G
  rw [localJac_scale,
    recast_pair h hp hq g.tie.first g.tie.second]
  simp only [map_mul,mul_assoc]

end J2.ThreeEightyFour.Atlas
