module

public import J2.Poles.PrincipalBound
public import J2.Residue.Concentrate
public import J2.Residue.Equality
public import J2.Residue.Unpad
public import J2.Poles.Outer
public import J2.Local.Unpad

/-! # One intermediate integral side above an inner column of exterior degree three

The inner pole at index 3 corresponds to index k + 4 on the parent.
All six remaining roots on the parent are too light to change it.
-/

@[expose] public section
noncomputable section
namespace J2.Poles
open Residue

variable {K : Type*} [Field K] {P Q : Plane K} {W : Polynomial K} {J : K} {a k : ℕ}

def inner (n : ℕ) (P : Plane K) := reindex (inward 1 1) (-(n:ℤ)) 1 P

structure BridgeJet (k : ℕ) (P Q : Plane K) (W : Polynomial K) (J : K) : Prop where
  pos : 6 ≤ k
  poly : Poly P Q (2*k+6) W
  first : Starts P (2*k)
  second : Starts Q (3*k)
  jn : J ≠ 0
  eqn : localJac (↑(2*k+6:ℕ)) (↑(3*k+9:ℕ)) P Q = MvPolynomial.C J*x K^(5*k+12)

namespace BridgeJet
variable (h : BridgeJet k P Q W J)
include h

theorem source : Source P Q (2*k+6) (3*k+9) 3 :=
  ⟨J,by rw [h.eqn,show (↑(2*k+6:ℕ)+(↑(3*k+9:ℕ):ℤ)-3).toNat = 5*k+12 by omega]⟩

theorem ord : (border P).rootMultiplicity 0 = 2*k := by rw [row_order_zero,h.first.ord]

open MvPolynomial in
theorem shift (z : K) (ha : 0 < a) :
    BridgeJet k (subst (x K) (shiftY a z) P) (subst (x K) (shiftY a z) Q)
      W J := by
  have he : border (shiftY a z) = Polynomial.X := by simp [shiftY,ha.ne']
  have hu : shiftY a z = moveY (-(Polynomial.C z*Polynomial.X^a)) := by simp [shiftY,moveY]
  refine ⟨h.pos,by rw [hu]; exact h.poly.move (by omega) _,h.first.shift he,h.second.shift he,h.jn,?_⟩
  rw [localJac_subst_y,h.eqn]; simp [shiftY,x,y]

theorem equation (hp : Bound (inward 1 1) P (-↑(2*k:ℕ))) (hq : Bound (inward 1 1) Q (-↑(3*k:ℕ))) :
    localJac 6 9 (inner (2*k) P) (inner (3*k) Q) = MvPolynomial.C J*x K^13 := by
  have he := inward_source hp hq h.eqn
  simp only [one_mul,Int.cast_one] at he
  rw [show (↑(2*k+6:ℕ):ℤ)+ -↑(2*k:ℕ) = 6 by omega,
    show (↑(3*k+9:ℕ):ℤ)+ -↑(3*k:ℕ) = 9 by omega] at he
  rw [show (-↑(2*k:ℕ) + -↑(3*k:ℕ) + 1 + (↑(5*k+12:ℕ):ℤ)).toNat = 13 by omega] at he
  exact he

variable [CharZero K] [IsAlgClosed K]

open Polynomial in
theorem focus (hr : W.coeff (k+4) = 0) :
    ∃ B V, Piece P Q B V (2*k) (5*k+30) ∧ border B = X^(2*k) ∧ entry V (k+4) (2*k-1) = 0 := by
  rw [← hr]
  exact h.poly.concentrate (by have := h.pos; omega : 0 < 2*k) (by decide : 0 < 6)
    rfl h.ord h.source (by have := h.pos; omega) (by have := h.pos; omega) (by omega)

theorem zoom (hp : Bound (inward 1 1) P (-↑(2*k:ℕ))) (hq : Bound (inward 1 1) Q (-↑(3*k:ℕ)))
    (hr : W.coeff (k+4) = 0) :
    ∃ B V, Piece (inner (2*k) P) (inner (3*k) Q) B V (2*k) 30 ∧ entry V 3 (2*k-1) = 0 := by
  obtain ⟨B,V,hw,hb,hv⟩ := h.focus hr
  have hk := h.pos
  have hh := hw.zoom (by omega) hb (by decide : 0 < 1) (by decide : 0 < 1)
    (by simpa using hp) (by omega : 1*(2*k)+(3*k+30) ≤ 1*(5*k+30))
  rw [zoom_eq (m := 3*k) hq] at hh
  obtain ⟨S,hh',hs⟩ := hh.unpad
  refine ⟨_,S,by simpa [inner] using hh',?_⟩
  rw [← entry_pad S 3 (2*k-1) (3*k),← hs,show 3+3*k = 1*(k+4)+1*(2*k-1) by omega]
  exact (entry_zoom 1 (by decide : 0 < 1) V (k+4) (2*k-1)).trans hv

end BridgeJet
end J2.Poles
