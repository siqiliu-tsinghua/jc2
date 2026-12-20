module

public import J2.ThreeEightyNine.TwoSides
public import J2.ThreeEightyNine.TwoLine

/-! # Products and the common quadratic test for the two sides -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Eights
open Polynomial Poles Residue Minors Hankel

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J : K} {f : K[X]} {T : ℕ → Plane K} {A z u v : K} {G : Plane K} {i j k : ℕ} {n : ℕ} {b c : K} {d e : K} {M F L H : K[X]} {B D : Plane K} {l r : ℕ}

omit [CharZero K] [IsAlgClosed K]

theorem zoom_pack (h : M.natDegree ≤ i) : zoom 1 1 (pack i M) = x K^i*vertical M := by
  rw [pack_sum h]
  conv_rhs => rw [M.as_sum_range_C_mul_X_pow' (show M.natDegree < i+1 by omega)]
  rw [map_sum,map_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hli := Finset.mem_range.mp hl
  simp only [map_mul,map_pow,zoom,subst_x,subst_C,subst_y,vertical_C,vertical_X,pow_one,mul_pow]
  rw [show x K^i = x K^(i-l)*x K^l by rw [← pow_add,Nat.sub_add_cancel (by omega)]]
  ring

theorem Covered.pack_left (h : M.natDegree ≤ i) (G : Plane K) : Covered M i (pack i M*G) := by
  refine ⟨zoom 1 1 G,0,?_⟩
  rw [map_mul,zoom_pack h,mul_zero,add_zero,mul_assoc]

theorem Covered.correct (h : Covered M i G) (hh : L.natDegree ≤ 1) :
    Covered M i (G-x K^(i+1)*pack 1 L) := by
  obtain ⟨U,V,he⟩ := h
  refine ⟨U,V-vertical L,?_⟩
  rw [map_sub,map_mul,he,zoom_pack hh,map_pow,show zoom 1 1 (x K) = x K by simp [zoom]]
  ring

theorem Covered.right (h : Covered M i G) (hb : x K^j ∣ zoom 1 1 B) :
    Covered M (i+j) (G*B) := by
  obtain ⟨U,V,he⟩ := h
  obtain ⟨W,hw⟩ := hb
  refine ⟨U*W,V*W,?_⟩
  rw [map_mul,he,hw,pow_add]; ring

theorem Covered.order (h : Covered M i G) : x K^i ∣ zoom 1 1 G := by
  obtain ⟨U,V,he⟩ := h
  exact ⟨_,he⟩

theorem Raised.mul (h : Raised A c e i G) (h' : Raised A c e j B) :
    Raised A c e (i+j) (G*B) := by
  intro z d hz hd
  rw [map_mul]
  exact (h z d hz hd).mul (h' z d hz hd)

theorem Raised.low (h : Raised A c e i G) (hj : j ≤ i) : Raised A c e j G :=
  fun z d hz hd => (h z d hz hd).low hj

theorem Raised.right (h : Raised A c e i G) (B : Plane K) : Raised A c e i (G*B) := by
  intro z d hz hd
  rw [map_mul]
  exact (h z d hz hd).right _

def quad (c e : K) : K[X] := X^2-C (2*c)*X+C e

def outerQuad (A c e : K) : Plane K := y K^2-MvPolynomial.C (2*c)*x K*y K+
  MvPolynomial.C e*x K^2-MvPolynomial.C A

theorem outer_raised (A c e : K) : Raised A c e 3 (outerQuad A c e) := by
  rintro z d rfl rfl
  refine ⟨2*MvPolynomial.C z*y K+x K*(MvPolynomial.C d + x K*y K)^2,?_⟩
  simp [side,outerQuad,map_ofNat]
  ring

theorem jet_y (K : Type*) [Field K] : Jet K 1 (y K) X 0 0 := by
  simpa [line2] using Jet.line (0:K)

theorem jet_x (K : Type*) [Field K] (i : ℕ) : Jet K i (x K^i) 1 0 0 := by
  simpa using Jet.single (1:K) i

theorem outer_jet (A c e : K) :
    Jet K 2 (outerQuad A c e) (quad c e) (-C A) 0 := by
  have h := ((jet_y K).sq.sub ((Jet.single (2*c) 1).mul (jet_y K))).add (Jet.single e 2)
  simpa [outerQuad,quad] using h.sub (Jet.constant A).step

end J2.ThreeEightyNine.Eights
