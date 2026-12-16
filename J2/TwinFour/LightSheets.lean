module

public import J2.TwinFour.LightRows

/-! # The two light sheets at fixed first coordinate and their common regular arcs -/

@[expose] public section
noncomputable section
namespace J2.TwinFour
open Polynomial Residue TwoRoots

variable {K : Type*} [Field K] {P Q T U V W A B L M N : Plane K}
    {a b s t c d e l p r J : K} {f g h G : K[X]} {i j k m n : ℕ}
    {σ τ : Plane K →+* RatPlane K}

namespace Atlas
variable (q : Atlas K)

def light (W : Plane K) := q.probe 1 W
def lightZ (W : Plane K) := W*q.outer 1 W
def lightH (W : Plane K) :=
  x K*(q.lightZ W^2-MvPolynomial.C q.drift*q.lightZ W-MvPolynomial.C q.right*x K*W)-
    MvPolynomial.C q.left*q.outer 1 W
def lightR (W : Plane K) :=
  MvPolynomial.C q.right*x K^2*W-MvPolynomial.C q.left*q.outer 1 W
def leading := -(C q.left*C q.gap)

theorem leading_ne : q.leading ≠ 0 :=
  neg_ne_zero.mpr (mul_ne_zero (C_ne_zero.mpr q.left_ne) (C_ne_zero.mpr q.gap_ne))

theorem light_Z (W : Plane K) : q.light W q.Z = embed K (q.lightZ W) := by
  rw [Z,map_mul,light,q.probe_u,lightZ,map_mul,← q.probe_v,pow_one]
  ring

theorem light_H (W : Plane K) : embed K (x K)*q.light W q.H = embed K (q.lightH W) := by
  have he (c : K) : q.light W (MvPolynomial.C c) = embed K (MvPolynomial.C c) := at_C _ _ _ _
  simp only [H,map_sub,map_mul,map_pow,he,q.light_Z,lightH]
  rw [light,q.probe_u,← q.probe_v,pow_one]
  ring

theorem light_R (W : Plane K) : embed K (x K)*q.light W q.R = embed K (q.lightR W) := by
  have he (c : K) : q.light W (MvPolynomial.C c) = embed K (MvPolynomial.C c) := at_C _ _ _ _
  simp only [R,map_sub,map_mul,map_pow,he,lightR]
  rw [light,q.probe_u,← q.probe_v,pow_one]
  ring

theorem Z_pole (W : Plane K) : Pole 0 (q.light W q.Z) (border W*C q.gap) :=
  ⟨_,by rw [pow_zero,one_mul,q.light_Z],by rw [lightZ,map_mul,q.outer_border (by decide)]⟩

theorem H_pole (W : Plane K) : Pole 1 (q.light W q.H) q.leading :=
  ⟨_,by rw [pow_one,q.light_H],by simp [lightH,leading,outer]⟩

theorem R_pole (W : Plane K) : Pole 1 (q.light W q.R) q.leading :=
  ⟨_,by rw [pow_one,q.light_R],by simp [lightR,leading,outer]⟩

theorem light_sheet : Sheet (q.light (y K)) q.H q.Z q.R 1 1 := by
  refine ⟨q.probe_C _ _,_,_,q.leading_ne,?_,q.H_pole _,q.Z_pole _,?_⟩
  · rw [border_y,mul_comm,natDegree_C_mul q.gap_ne,natDegree_X]
  rw [map_one,one_mul,pow_one]
  exact q.R_pole _

theorem light_sheets : Sheets (q.light (y K)) (q.flip.light (y K)) q.H q.Z q.R 1 := by
  have h := q.flip.light_sheet
  rw [flip_Z,flip_H,flip_R] at h
  obtain ⟨f,g,hf,hg,hz,hh,T,he,ht⟩ := h.lead
  refine ⟨q.light_sheet,h.const,f,g,hf,hg,hz,hh,-T,?_,?_⟩
  · rw [map_neg,mul_neg] at he
    rw [map_neg,← he,neg_neg]
  rw [map_neg,ht,map_neg,neg_mul]

theorem light_value (hp : Bound ordinary P (↑(18*n:ℕ)))
    (hs : Bound (inward 2 1) (frame q.z q.l P) (-↑(14*n:ℕ))) (W : Plane K) :
    embed K (x K)^(4*n)*q.light W (back (18*n) P) =
      embed K (subst (x K) W (q.row n P)) := by
  have he : zoom 2 1 (frame q.z q.l P) = x K^(14*n)*q.row n P := zoom_eq (a := 2) (b := 1) hs
  have hh := congrArg (subst (x K) W) he
  rw [map_mul,map_pow,subst_x] at hh
  exact q.probe_value hp hh (by omega)

theorem output (hp : Bound ordinary P (↑(18*n:ℕ)))
    (hs : Bound (inward 2 1) (frame q.z q.l P) (-↑(14*n:ℕ))) :
    Pole (4*n) (q.light (y K) (back (18*n) P)) (border (q.row n P)) :=
  ⟨_,by simpa using q.light_value hp hs (y K),rfl⟩

def path (g : K[X]) := x K^4*y K+along g

theorem path_regular (hp : Bound ordinary P (↑(18*n:ℕ)))
    (hs : Bound (inward 2 1) (frame q.z q.l P) (-↑(14*n:ℕ)))
    (hv : x K^(4*n) ∣ subst (x K) (path g) (q.row n P)) :
    Limited 0 (q.light (path g) (back (18*n) P)) := by
  obtain ⟨T,hT⟩ := hv
  have ht := q.light_value hp hs (path g)
  rw [hT,map_mul,map_pow] at ht
  rw [mul_left_cancel₀ (pow_ne_zero _ (sx_ne K)) ht]
  exact (Pole.regular T).bound

variable {q}

theorem Sector.path [CharZero K] [IsAlgClosed K] (h : q.Sector P Q f J) :
    ∃ g : K[X], Limited 0 (q.light (path g) (back 36 P)) ∧
      Limited 0 (q.light (path g) (back 54 Q)) := by
  obtain ⟨g,h₁,h₂⟩ := h.rows.arc
  exact ⟨g,q.path_regular (n := 2) h.hp h.rows.left h₁,
    q.path_regular (n := 3) h.hq h.rows.right h₂⟩

end Atlas

end J2.TwinFour
