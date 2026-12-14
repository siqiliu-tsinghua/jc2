module

public import J2.Moment.PowerCutoff
public import J2.Poles.SingleMoment

/-! # A single multiple root on a column with two separate degree bounds -/

@[expose] public section
noncomputable section
namespace J2.Poles.Face
open Polynomial Residue

variable {K : Type*} [Field K] {P Q : Plane K} {f : Polynomial K} {J : K}
    {r s D c B p k i j d l N : ℕ}

theorem power_top (h : Face r s D c B P Q f J) (p : ℕ) :
    (slice (P^p) (p*(r*B))).eval 0 = 1 := by
  rw [slice_border,map_pow,h.first,← show ((f^r)^p).natDegree = p*(r*B) by
    rw [natDegree_pow,natDegree_pow,h.degree]]
  exact ((h.monic.pow _).pow _).coeff_natDegree

variable [CharZero K] [IsAlgClosed K]

/-- The monic normalization is only required at the origin. The leading
coefficient of the full column may have other horizontal roots. -/
theorem single_box (h : Face r s D c B P Q f J)
    (u : Moment.Box P (r*D) (r*B)) (v : Moment.Box Q (s*D) (s*B))
    (hz : f.rootMultiplicity 0 = k) (hk : 0 < k) (hm : k < B)
    (hs : ∀ t : K, t ≠ 0 → f.rootMultiplicity t ≤ 1)
    (hp : 0 < p) (hc : c*(p*r) ≤ p*(r*D)) (he : c = l+1)
    (hd : p*(r*D)+d = s*D) (hf : p*(r*B) ≤ j+1+s*B)
    (hw : (j+1)*(p*(r*D)) < p*(r*B)) (ha : d < i)
    (hi : i+2*(p*(r*D)) < N)
    (ht : ((p*(r*D):ℕ)+i-(s*D:ℕ):ℤ)*↑(p*r:ℕ) < ↑(p*(r*D):ℕ)) :
    Value (P^p) (y K^j*Q) (p*(r*k)) N i 0 := by
  have hn := Nat.mul_pos (Nat.zero_lt_of_lt h.left) h.dp
  have hj : (↑(r*D:ℕ):ℤ)+↑(s*D:ℕ)-↑((r+s)*D-c:ℕ) = ↑l+1 := by
    rw [← Nat.cast_add,← add_mul,Nat.cast_sub h.bound]
    omega
  obtain ⟨T,R,hr,hb,hz'⟩ := u.power_cutoff v hp hn (h.power_top p) hd hf hw
    h.equation hj ha (by omega : i < N)
  exact h.single_moment hr hb hp hz hk hm hs hc hi ht hz'

end J2.Poles.Face
