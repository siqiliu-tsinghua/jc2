module

public import J2.TwoForty.Triple.Top

/-! # The nonzero order-45 test at the simple split -/

@[expose] public section
noncomputable section
namespace J2.TwoForty.First
open MvPolynomial Residue Cluster

variable {K : Type*} [Field K] {P Q G W L : Plane K} {f : Polynomial K} {J c d e : K}

theorem zoom_corrected (t : Tie P Q 3 4 4 8 3) (c d e : K) :
    zoom 8 3 (corrected P Q 12 c d e) =
      x K^384*corrected (focus 8 3 12 P) (focus 8 3 16 Q) 4 c d e := by
  have hp : zoom 8 3 P = x K^96*focus 8 3 12 P := zoom_eq (m := 96) t.first
  have hq : zoom 8 3 Q = x K^128*focus 8 3 16 Q := zoom_eq (m := 128) t.second
  simp only [corrected,map_sub,map_mul,map_pow,hp,hq,show zoom 8 3 (x K) = x K^3 from subst_x ..,
    show ∀ u : K, zoom 8 3 (C u) = C u from fun u => subst_C ..]
  ring

/-- The weight has degree two and the order-fifteen row has degree
thirty-three. Their product reaches the exact residue slot. -/
theorem detected [CharZero K] (t : Tie P Q 3 4 4 8 3)
    (h : Fourfold (focus 8 3 12 P) (focus 8 3 16 Q) f J)
    (hg : zoom 8 3 G = x K^8*L) (hl : (border L).natDegree = 1)
    (hv : ∀ c d e : K, Value (P^3) (G^2*corrected P Q 12 c d e) 36 512 45 0) :
    False := by
  obtain ⟨c,d,e,W,he⟩ := h.subtract
  have hu := h.top he
  have ht : zoom 8 3 (G^2*corrected P Q 12 c d e) = x K^415*(L^2*W) := by
    rw [map_mul,map_pow,hg,zoom_corrected t,he]
    ring
  have hw := (hv c d e).zoom_to (by decide) t.ap t.bp (t.first.inward_power 3)
    ht (j := 0) (M := 1) rfl (by decide)
  have hx : focus 8 3 (3*12) (P^3) = (focus 8 3 12 P)^3 := by
    rw [focus,Nat.cast_mul,show -((↑(8:ℕ):ℤ)*(↑(3:ℕ)*↑(12:ℕ))) =
      (↑(3:ℕ):ℤ)*(-(↑(8:ℕ)*↑(12:ℕ))) by ring,t.first.reindex_pow]
    rfl
  rw [hx] at hw
  have hd : (border (L^2*W)).natDegree = 35 := by
    have hl' : border L ≠ 0 := fun hz => by simp [hz] at hl
    have hu' : border W ≠ 0 := fun hz => by simp [hz] at hu
    rw [map_mul,map_pow,Polynomial.natDegree_mul (pow_ne_zero _ hl') hu',
      Polynomial.natDegree_pow,hl,hu]
  have hm := (hw.detect (R := border (L^2*W)) (by decide) (by decide)
    (by rw [map_pow,Polynomial.natDegree_pow,h.deg])
    (by rw [sub_self];exact dvd_zero _) (by omega)).mp rfl
  omega

end J2.TwoForty.First
