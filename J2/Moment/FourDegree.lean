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

/-- The four reflection lengths may form any arithmetic progression. -/
theorem hankel_sloped {A B C' : ℕ} (h : A+C'=B+B)
    (ha : a.natDegree ≤ A) (hb : b.natDegree ≤ B) (hc : c.natDegree ≤ C')
    (ht : X^d ∣ hankel (reflect A a) (reflect B b) (reflect C' c)) :
    (hankel a b c).natDegree ≤ B+B-d := by
  apply reflected_bound (m := B+B) (n := d)
  · unfold hankel
    exact (natDegree_sub_le ..).trans (max_le
      (natDegree_mul_le.trans ((Nat.add_le_add ha hc).trans_eq h))
      (natDegree_mul_le.trans (Nat.add_le_add hb hb)))
  rwa [hankel,reflect_sub,reflect_mul _ _ hb hb,← h,reflect_mul _ _ ha hc]

theorem skew_sloped {A B D F : ℕ} (h₁ : A+D=B+B) (h₂ : B+F=D+D)
    (ha : a.natDegree ≤ A) (hb : b.natDegree ≤ B)
    (hc : c.natDegree ≤ D) (hf : f.natDegree ≤ F)
    (ht : X^d ∣ skew (reflect A a) (reflect B b) (reflect D c) (reflect F f)) :
    (skew a b c f).natDegree ≤ B+B+B-d := by
  have hs (a b c f : Polynomial K) :
      skew a b c f = a*a*f-C (3:K)*(a*b*c)+C (2:K)*(b*b*b) := by
    rw [skew,map_ofNat,map_ofNat]; ring
  have hw {i j : ℕ} {u v : Polynomial K} (hu : u.natDegree ≤ i) (hv : v.natDegree ≤ j) :
      (u*v).natDegree ≤ i+j := natDegree_mul_le.trans (Nat.add_le_add hu hv)
  have he : B+B+B = A+B+D := by omega
  have he' : A+B+D = A+A+F := by omega
  rw [hs]
  apply reflected_bound (m := B+B+B) (n := d)
  · exact (natDegree_add_le ..).trans (max_le ((natDegree_sub_le ..).trans (max_le
      ((hw (hw ha ha) hf).trans_eq (he.trans he').symm)
      ((natDegree_C_mul_le ..).trans ((hw (hw ha hb) hc).trans_eq he.symm))))
      ((natDegree_C_mul_le ..).trans (hw (hw hb hb) hb)))
  rw [reflect_add,reflect_sub,reflect_C_mul,reflect_C_mul,reflect_mul _ _ (hw hb hb) hb,
    he,reflect_mul _ _ (hw ha hb) hc,he',reflect_mul _ _ (hw ha ha) hf,
    reflect_mul _ _ ha ha,reflect_mul _ _ ha hb,reflect_mul _ _ hb hb,← hs]
  exact ht

theorem Four.sloped [CharZero K] [IsAlgClosed K] {E F : ℕ} {l : ℤ} {A B D H : ℕ}
    (h₄ : A+D=B+B) (h₅ : B+H=D+D)
    (h : Four P Q m (reflect A a) (reflect B b) (reflect D c) (reflect H f))
    (hm : 0 < m) (hp : (slice P m).eval 0 = 1) (hj : Power P Q E F l)
    (hc : l*m ≤ E) (hh : ((E:ℤ)+i-F)*m = E) (hk : 0 < k) (he : k*m = E)
    (h₀ : a.natDegree ≤ A) (h₁ : b.natDegree ≤ B)
    (h₂ : c.natDegree ≤ D) (h₃ : f.natDegree ≤ H) :
    a.natDegree ≤ A-i ∧ ((reflect A a).coeff i ≠ 0 →
      (hankel a b c).natDegree ≤ B+B-2*(i+k) ∧
      (skew a b c f).natDegree ≤ B+B+B-3*(i+k)) := by
  have hm' := Int.natCast_pos.mpr hm
  refine ⟨reflected_bound h₀ (X_pow_dvd_iff.mpr ?_),?_⟩
  · intro u hu
    apply h.first.zero_unit hm hp hj hc
    exact (mul_lt_mul_of_pos_right (by omega : (E:ℤ)+u-F < (E:ℤ)+i-F) hm').trans_eq hh
  · intro hi
    obtain ⟨_,hd,ht⟩ := h.orders hm hp hj hc hi hh hk he
    exact ⟨hankel_sloped h₄ h₀ h₁ h₂ hd,skew_sloped h₄ h₅ h₀ h₁ h₂ h₃ ht⟩

theorem hankel_bound (ha : a.natDegree ≤ M) (hb : b.natDegree ≤ M)
    (hc : c.natDegree ≤ M)
    (ht : X^d ∣ hankel (reflect M a) (reflect M b) (reflect M c)) :
    (hankel a b c).natDegree ≤ M+M-d :=
  hankel_sloped rfl ha hb hc ht

theorem skew_bound (ha : a.natDegree ≤ M) (hb : b.natDegree ≤ M)
    (hc : c.natDegree ≤ M) (hf : f.natDegree ≤ M)
    (ht : X^d ∣ skew (reflect M a) (reflect M b) (reflect M c) (reflect M f)) :
    (skew a b c f).natDegree ≤ M+M+M-d :=
  skew_sloped rfl rfl ha hb hc hf ht

theorem Four.degrees [CharZero K] [IsAlgClosed K] {E F : ℕ} {l : ℤ}
    (h : Four P Q m (reflect M a) (reflect M b) (reflect M c) (reflect M f))
    (hm : 0 < m) (hp : (slice P m).eval 0 = 1) (hj : Power P Q E F l)
    (hc : l*m ≤ E) (hh : ((E:ℤ)+i-F)*m = E) (hk : 0 < k) (he : k*m = E)
    (h₀ : a.natDegree ≤ M) (h₁ : b.natDegree ≤ M)
    (h₂ : c.natDegree ≤ M) (h₃ : f.natDegree ≤ M) :
    a.natDegree ≤ M-i ∧ ((reflect M a).coeff i ≠ 0 →
      (hankel a b c).natDegree ≤ M+M-2*(i+k) ∧
      (skew a b c f).natDegree ≤ M+M+M-3*(i+k)) :=
  h.sloped rfl rfl hm hp hj hc hh hk he h₀ h₁ h₂ h₃

end J2.Moment
