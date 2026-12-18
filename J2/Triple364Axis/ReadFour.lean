module

public import J2.Triple364Axis.Read
public import J2.Triple364Axis.Angular
public import J2.Residue.UnitLeading

/-! # The tenth residue through the translations of a fourfold root -/

@[expose] public section
noncomputable section
namespace J2.Triple364Axis
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] {P Q R H G U V : Plane K}
    {A B T f g F S : K[X]} {a b z u v w J : K} {m i j n k : ℕ}
variable {c t x y₁ x₁ x₂ x₃ A₀ B₀ D₀ : K} {L : K[X]}
open MomentOrder RatioMoment

variable [IsAlgClosed K]

namespace Setup
variable (h : Setup P Q f L J)
include h

theorem before_ten (i : ℕ) (hi : i < 10) : Quiet P Q 128 i := by
  by_cases he : i = 9
  · rw [he]; exact h.ninth (by rw [h.orders_four]; decide)
  exact h.prior _ (by omega)

theorem read_four (hz : f.rootMultiplicity z = 4)
    (hf : f = (X-C z)^4*F) (hg : g.eval z ≠ 0)
    (hv : Value (center z P) (center z (vertical ((X-C z)*g)*Q)) 12 128 10 v) :
    ∃ p e d t : K, FivePairs.AngleData p e d t ∧ ratio (F.eval z) (v/g.eval z) J = e^9/(d*t)^2 := by
  have hs := h.chart hz (by decide)
  obtain ⟨U,V,path,h',t⟩ :=
    hs.forced (by decide +kernel) (by decide : Nat.Coprime 5 3) rfl
  have ha := t.endForm h' path h.first h.second (h.centered z) hf
    (d := 1) rfl (by decide) rfl
  simp only [Nat.cast_one,div_one,Nat.cast_ofNat] at ha
  have ht : center z (vertical (X-C z)) = y K := by simp [center]
  rw [map_mul,map_mul (vertical : K[X] →ₐ[K] Plane K),map_mul,ht] at hv
  have hm := (h.past h.before_ten hz (by decide)).move
    (G := y K*center z (vertical g)) (v := v) (by decide) path (by rwa [pow_one])
  rw [pow_one] at hm
  have hG : Bound (inward 5 3) (center z (vertical g)) (-((↑(5:ℕ):ℤ)*↑(0:ℕ))) := by
    simpa using nonpos (center z (vertical g)) 5 3
  obtain ⟨hy,he⟩ := MomentOrder.y_lead K 5 3 1
  rw [pow_one] at hy he
  obtain ⟨hl,hL⟩ := hy.initial_mul hG
  obtain ⟨hq,hQ⟩ := hl.initial_mul t.second
  obtain ⟨T,hT,hr,hd⟩ := hm.leading (by decide) t.ap t.bp t.first
    hq rfl (by decide) ha.da
  rw [hQ,hL,he,pow_one,initial_unit _ t.ap t.bp,border_vertical,mul_comm X,mul_assoc] at hd
  refine angle ha h.jn (T := T*C (g.eval z)⁻¹) ?_ ?_ ?_
  · rwa [degree_mul_C (inv_ne_zero hg)]
  · rw [coeff_mul_C,hr]; ring
  convert dvd_mul_of_dvd_left hd (C (g.eval z)⁻¹) using 1
  rw [sub_mul,mul_right_comm (C _),← map_mul,mul_inv_cancel₀ hg,map_one,one_mul]

end Setup

end J2.Triple364Axis
