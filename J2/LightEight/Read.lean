module

public import J2.LightEight.Expansion
public import J2.DoubleSeven.Rows

/-! # Reading the weighted residue after canceling powers of the span -/

@[expose] public section
noncomputable section
namespace J2.LightEight
open Polynomial Poles Residue DoubleSeven

variable {K : Type*} [Field K] {P Q R W U : Plane K} {F G H E Z f : K[X]}
    {a b c d u v w e τ β α J t : K} {j k i r l : ℕ}
open TwoTwentyEight hiding Twin
variable {L : Four K}

def combine (F G H : K[X]) (L : Four K) (r : ℕ) :=
  (L.mul ⟨1,F,G,H⟩).get r

private theorem lower (q : K[X]) (e : i = j+k)
    (h : rho i (C (β^r)*(span K^j*q)) = 0) (hn : β ≠ 0) : rho k q = 0 := by
  rw [e,rho_C,rho_shift] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hn)

theorem Expansion.read [CharZero K] [IsAlgClosed K]
    (h : Expansion β U j L) (hn : β ≠ 0)
    (o : Rows W α (C β*F) (C β^2*G) (C β^3*H)) (s : Twin P Q R f J) (z : Clearing P Q W)
    (g : Vanishes P Q U r) (hr : r ≤ 3) (hk : 2*r+1 = j+k) :
    rho k (combine F G H L r) = 0 := by
  refine lower (r := r) _ hk ?_ hn
  interval_cases r
  · have hv := o.read0 s z g
    rw [h.zero] at hv
    simpa [combine,Four.get,Four.mul] using hv
  · have hv := o.read1 s z g
    have he : C (β^1)*(span K^j*combine F G H L 1) =
        coeffX U 0*(C β*F)+span K^2*coeffX U 1 := by
      rw [h.zero,h.one,pow_one]
      unfold combine
      simp only [Four.get,Four.mul]; ring
    rw [he,map_add,rho_shift _ 2 1]
    exact hv
  · have hv := o.read2 s z g
    have he : C (β^2)*(span K^j*combine F G H L 2) =
        coeffX U 0*(C β^2*G)+span K^2*(coeffX U 1*(C β*F))+span K^4*coeffX U 2 := by
      rw [h.zero,← mul_assoc (span K^2),h.one,h.two,map_pow]
      simp only [combine,Four.get,Four.mul]; ring
    rw [he,map_add,map_add,rho_shift _ 2 3,rho_shift _ 4 1]
    exact hv
  · have hv := o.read3 s z g
    have he : C (β^3)*(span K^j*combine F G H L 3) =
        coeffX U 0*(C β^3*H)+span K^2*(coeffX U 1*(C β^2*G))+
        span K^4*(coeffX U 2*(C β*F))+span K^6*coeffX U 3 := by
      rw [h.zero,← mul_assoc (span K^2),← mul_assoc (span K^4),h.one,h.two,h.three,map_pow]
      simp only [combine,Four.get,Four.mul]; ring
    rw [he,map_add,map_add,map_add,rho_shift _ 2 5,rho_shift _ 4 3,rho_shift _ 6 1]
    exact hv

end J2.LightEight
