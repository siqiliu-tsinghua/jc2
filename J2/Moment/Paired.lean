module

public import J2.Moment.SecondOrder
public import J2.Moment.Free
public import J2.Moment.BoxQuotient

/-! # Two consecutive moments of a rational power -/

@[expose] public section
noncomputable section
namespace J2.Moment
open Residue

variable {K : Type*} [Field K] {P Q B D R S : Plane K} {m k E F i N : ℕ} {c : ℤ}
variable {a b : Polynomial K} [CharZero K] [IsAlgClosed K]

theorem Mark.zero_ratio (h : Mark P Q m a) (hm : 0 < m) (hp : (slice P m).eval 0 = 1)
    (hj : Ratio P Q E F c) (hc : c*m ≤ E)
    (hh : ((E:ℤ)+i-F)*m < E) : a.coeff i = 0 := by
  obtain ⟨B,R,hR,hB,he⟩ := (h.poly_unit hp).jet hm (N := i+2*E+1) (by omega)
  by_contra hn
  obtain ⟨z,k,U,W,hk,hl,_,hu,hU,hW⟩ := hR.pole hm (by omega : i < i+2*E+1)
    ((he i (by omega)).trans_ne hn)
  exact (shrink_weight hh hk hl).not_ge
    (Ratio.weight hu hk hU (by omega) hW (hj.centered z) (less_count hc hl))

theorem Mark.double_order (h : Mark P Q m a) (g : Mark P (y K*Q) m b)
    (hm : 0 < m) (hp : (slice P m).eval 0 = 1)
    (hj : Ratio P Q E F c) (hc : c*m ≤ E)
    (hh : ((E:ℤ)+i-F)*m < 2*E)
    (h₀ : ∀ j ≤ i, a.coeff j = 0) : b.coeff i = 0 := by
  obtain ⟨B,R,hR,hB,he⟩ := (h.poly_unit hp).jet hm (N := i+2*E+1) (by omega)
  obtain ⟨D,S,hS,hD,hf⟩ := (g.poly_unit hp).jet hm (N := i+2*E+1) (by omega)
  rw [← hf i (by omega)]
  exact second_order hR (replace_factor hS hR (hD.trans hB.symm)) hm hj hc (by omega) hh
    fun j hj => (he j (by omega)).trans (h₀ j hj)

open MvPolynomial in
omit [CharZero K] [IsAlgClosed K] in
theorem Box.read_pair {n M L d e : ℕ} {Z : Plane K}
    (hp : Box P m M) (hq : Box Q n L) (hz : Box Z d e) (hm : 0 < m)
    (hi : m+d = 2+n) (hj : M+e = L) (he : x K^(d+1) ∣ Q-P*Z) :
    Mark (turn m M P) (turn n L Q) m (slice (turn d e Z) 1) ∧
    Mark (turn m M P) (y K*turn n L Q) m (slice (turn d e Z) 0) := by
  have hl := turn_low he (by omega : m+d+1 = d+1+m) hm (M+e)
  rw [map_sub,hp.turn_mul hz,hi,hj,hq.turn_shift,pow_two,mul_assoc] at hl
  have hu := (turn_bound m M P).right
  obtain ⟨L,hL,hv,ha⟩ := extract hu hm hl
  obtain ⟨T,hT,ht,_⟩ := extract hu hm hL
  exact ⟨⟨hu,T,hT,by rw [ht,ha]⟩,⟨hu,L,hL,hv⟩⟩

end J2.Moment
