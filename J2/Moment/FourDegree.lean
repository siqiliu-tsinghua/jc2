module

public import J2.Moment.Four
public import J2.Moment.Reflection

/-! # Degree bounds of the two invariant combinations of four reflected moments -/

@[expose] public section
noncomputable section
namespace J2.Moment
open Polynomial Residue

variable {K : Type*} [Field K] {P Q Z : Plane K} {m M n N h d e k i : ℕ}
    {a b c f G : Polynomial K}

theorem hankel_bound (ha : a.natDegree ≤ M) (hb : b.natDegree ≤ M)
    (hc : c.natDegree ≤ M)
    (ht : X^d ∣ hankel (reflect M a) (reflect M b) (reflect M c)) :
    (hankel a b c).natDegree ≤ M+M-d := by
  apply reflected_bound (m := M+M) (n := d)
  · unfold hankel
    exact (natDegree_sub_le ..).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add ha hc))
      (natDegree_mul_le.trans (Nat.add_le_add hb hb)))
  rwa [hankel,reflect_sub,reflect_mul _ _ ha hc,reflect_mul _ _ hb hb]

theorem skew_bound (ha : a.natDegree ≤ M) (hb : b.natDegree ≤ M)
    (hc : c.natDegree ≤ M) (hf : f.natDegree ≤ M)
    (ht : X^d ∣ skew (reflect M a) (reflect M b) (reflect M c) (reflect M f)) :
    (skew a b c f).natDegree ≤ M+M+M-d := by
  have hs (a b c f : Polynomial K) :
      skew a b c f = a*a*f-C (3:K)*(a*b*c)+C (2:K)*(b*b*b) := by
    rw [skew,map_ofNat,map_ofNat]; ring
  have hw {u v : Polynomial K} (hu : u.natDegree ≤ M) (hv : v.natDegree ≤ M) :
      (u*v).natDegree ≤ M+M := natDegree_mul_le.trans (Nat.add_le_add hu hv)
  have hl {u v w : Polynomial K} (hu : u.natDegree ≤ M) (hv : v.natDegree ≤ M)
      (hw' : w.natDegree ≤ M) : (u*v*w).natDegree ≤ M+M+M :=
    natDegree_mul_le.trans (Nat.add_le_add (hw hu hv) hw')
  rw [hs]
  apply reflected_bound (m := M+M+M) (n := d)
  · exact (natDegree_add_le ..).trans (max_le ((natDegree_sub_le ..).trans (max_le
      (hl ha ha hf) ((natDegree_C_mul_le ..).trans (hl ha hb hc))))
      ((natDegree_C_mul_le ..).trans (hl hb hb hb)))
  rw [reflect_add,reflect_sub,reflect_C_mul,reflect_C_mul,reflect_mul _ _ (hw ha ha) hf,
    reflect_mul _ _ (hw ha hb) hc,reflect_mul _ _ (hw hb hb) hb,
    reflect_mul _ _ ha ha,reflect_mul _ _ ha hb,reflect_mul _ _ hb hb,← hs]
  exact ht

theorem Four.degrees [CharZero K] [IsAlgClosed K] {E F : ℕ} {l : ℤ}
    (h : Four P Q m (reflect M a) (reflect M b) (reflect M c) (reflect M f))
    (hm : 0 < m) (hp : (slice P m).eval 0 = 1) (hj : Power P Q E F l)
    (hc : l*m ≤ E) (hh : ((E:ℤ)+i-F)*m = E) (hk : 0 < k) (he : k*m = E)
    (h₀ : a.natDegree ≤ M) (h₁ : b.natDegree ≤ M)
    (h₂ : c.natDegree ≤ M) (h₃ : f.natDegree ≤ M) :
    a.natDegree ≤ M-i ∧ ((reflect M a).coeff i ≠ 0 →
      (hankel a b c).natDegree ≤ M+M-2*(i+k) ∧
      (skew a b c f).natDegree ≤ M+M+M-3*(i+k)) := by
  have hm' := Int.natCast_pos.mpr hm
  refine ⟨reflected_bound h₀ (X_pow_dvd_iff.mpr ?_),?_⟩
  · intro u hu
    apply h.first.zero_unit hm hp hj hc
    exact (mul_lt_mul_of_pos_right (by omega : (E:ℤ)+u-F < (E:ℤ)+i-F) hm').trans_eq hh
  · intro hi
    obtain ⟨_,hd,ht⟩ := h.orders hm hp hj hc hi hh hk he
    exact ⟨hankel_bound h₀ h₁ h₂ hd,skew_bound h₀ h₁ h₂ h₃ ht⟩

end J2.Moment
