module

public import J2.Poles.BridgeJet

/-! # A monic intermediate column with six remaining roots -/

@[expose] public section
noncomputable section
namespace J2.Poles
open Residue

variable {K : Type*} [Field K] {P Q R : Plane K} {J : K} {a k : ℕ}

structure Bridge (k : ℕ) (P Q R : Plane K) (J : K) : Prop where
  pos : 6 ≤ k
  table : Table P Q R (2*k+6) (3*k+9) 5
  first : Starts P (2*k)
  second : Starts Q (3*k)
  jn : J ≠ 0
  eqn : localJac (↑(2*k+6:ℕ)) (↑(3*k+9:ℕ)) P Q = MvPolynomial.C J*x K^(5*k+12)

namespace Bridge
variable (h : Bridge k P Q R J)
include h

theorem jet : BridgeJet k P Q (slice R (2*k+6-1)) J :=
  ⟨h.pos,h.table.poly,h.first,h.second,h.jn,h.eqn⟩

theorem source : Source P Q (2*k+6) (3*k+9) 3 :=
  ⟨J,by rw [h.eqn,show (↑(2*k+6:ℕ)+(↑(3*k+9:ℕ):ℤ)-3).toNat = 5*k+12 by omega]⟩

theorem ord : (border P).rootMultiplicity 0 = 2*k := by rw [row_order_zero,h.first.ord]

open MvPolynomial in
theorem shift (z : K) (ha : 0 < a) (hb : a ≤ 5) :
    Bridge k (subst (x K) (shiftY a z) P) (subst (x K) (shiftY a z) Q)
      (subst (x K) (shiftY a z) R) J := by
  have he : border (shiftY a z) = Polynomial.X := by simp [shiftY,ha.ne']
  refine ⟨h.pos,h.table.shear hb z,h.first.shift he,h.second.shift he,h.jn,?_⟩
  rw [localJac_subst_y,h.eqn]; simp [shiftY,x,y]

theorem equation (hp : Bound (inward 1 1) P (-↑(2*k:ℕ))) (hq : Bound (inward 1 1) Q (-↑(3*k:ℕ))) :
    localJac 6 9 (inner (2*k) P) (inner (3*k) Q) = MvPolynomial.C J*x K^13 :=
  h.jet.equation hp hq

variable [CharZero K] [IsAlgClosed K]

theorem guide (hp : Level (dir 1 1) P (2*k+6)) : Level (dir 1 1) Q (3*k+9) := by
  have hn := h.first.ne
  have hd := h.table.monic.border_degree
  have ht := h.ord
  have hv := h.pos
  have hm : Tall P (↑(2*k+6:ℕ)) 3 (border P) :=
    ⟨by omega,by decide,layer_border rfl hn _,
      not_full_of_order hn (show 0 < (border P).rootMultiplicity 0 by omega) (by omega),
      by rw [hd]; omega⟩
  have hg := hm.outer (layer_border rfl h.second.ne (↑(3*k+9:ℕ)))
    h.jn (by omega : (↑(5*k+12:ℕ):ℤ) = ↑(2*k+6:ℕ)+↑(3*k+9:ℕ)-3) h.eqn
  have hv := h.table.monic.border_top
  rw [border_coeff] at hv
  have hg' : Guides P (↑((2*k+6)*1:ℕ)) Q (↑((3*k+9)*1:ℕ)) (↑((3*k+9)*1:ℕ)) := by simpa using hg.1
  exact hg'.bound_at (l := 1) (by omega) (by omega)
    (MvPolynomial.mem_support_iff.mpr (hv.trans_ne one_ne_zero))
    (fun hz => h.second.ne (by rw [hz,map_zero])) hp

open Polynomial in
theorem focus (hr : entry R (k+4) (2*k+6-1) = 0) :
    ∃ B V, Piece P Q B V (2*k) (5*k+30) ∧ border B = X^(2*k) ∧ entry V (k+4) (2*k-1) = 0 :=
  h.jet.focus (by rw [slice_coeff]; exact hr)

theorem zoom (hp : Bound (inward 1 1) P (-↑(2*k:ℕ))) (hq : Bound (inward 1 1) Q (-↑(3*k:ℕ)))
    (hr : entry R (k+4) (2*k+6-1) = 0) :
    ∃ B V, Piece (inner (2*k) P) (inner (3*k) Q) B V (2*k) 30 ∧ entry V 3 (2*k-1) = 0 :=
  h.jet.zoom hp hq (by rw [slice_coeff]; exact hr)

theorem lower (hr : entry R (k+4) (2*k+6-1) ≠ 0)
    (A : Plane K → Plane K → Prop) (base : A P Q)
    (step : ∀ {U V : Plane K} {i : ℕ} (z : K), 1 < i → i ≤ 5 → A U V →
      A (subst (x K) (shiftY i z) U) (subst (x K) (shiftY i z) V)) :
    ∃ U V S, Bridge k U V S J ∧ A U V ∧ Level (dir 1 1) U (2*k+6) ∧ Level (dir 1 1) V (3*k+9) := by
  let T := fun U V => (∃ S, Bridge k U V S J) ∧ A U V
  obtain ⟨U,V,⟨⟨S,hS⟩,hA⟩,hu⟩ := h.table.equality_lower (by omega) h.source (by omega)
    (G := 8*k+24) (H := 12*k+36) (by omega) (by omega) (by omega) hr
    (d := 4*k+16) (by omega) (by
      rw [show (↑(8*k+24:ℕ):ℤ)+↑(4*k+16:ℕ)-↑(12*k+36:ℕ) = 4 by omega]; omega)
    (l := 1) (by omega)
    T ⟨⟨R,h⟩,base⟩ (by
      rintro U V i z hi hi' ⟨⟨S,g⟩,hA⟩
      exact ⟨⟨_,g.shift z (by omega) hi'⟩,step z hi hi' hA⟩)
    (k := 5) (by decide) (by decide) h.table.first
  exact ⟨U,V,S,hS,hA,hu,hS.guide hu⟩

end Bridge
end J2.Poles
