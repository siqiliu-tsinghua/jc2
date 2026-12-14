module

public import J2.Eightfold.Many
public import J2.Twisted.Raw

/-! # The common square with exactly two marked octuples -/

@[expose] public section
noncomputable section
namespace J2.Eightfold
open Polynomial Residue

variable {K : Type*} [Field K] {f H M T : Polynomial K} {w J a : K}
    {B : ℕ} {P Q : Plane K}

theorem Square.normalize (s : Square f H M) (hw : w ≠ 0) (he : H = C w*T) :
    Square f T (C (w^8)*M) := by
  have hn := pow_ne_zero 8 hw
  have h₀ := mul_ne_zero (C_ne_zero.mpr hn) s.light
  refine ⟨by intro hz; have := s.heavy; simp [he,hz] at this,h₀,?_,?_,?_⟩
  · rw [s.mother,he,mul_pow,map_pow]
    ring
  · intro z
    rw [rootMultiplicity_mul h₀,rootMultiplicity_C,zero_add]
    exact s.orders z
  obtain ⟨E,c,d,hc,heq⟩ := s.eqn
  refine ⟨E,c/w^8,d*w^4,div_ne_zero hc hn,?_⟩
  rw [he,mul_pow,← map_pow,← mul_assoc (C d),← map_mul] at heq
  rw [← mul_assoc,← map_mul,div_mul_cancel₀ _ hn]
  exact heq

variable [CharZero K] [IsAlgClosed K]

theorem Many.paired (h : Many B P Q f J) (hd : 8 < B) (hu : B ≤ 24)
    (hl : ∃ t, f.rootMultiplicity t = 1)
    (hp : Bound (axis 0) P 6) (hq : Bound (axis 0) Q 9) :
    ∃ (z : K) (M : Polynomial K), z ≠ 0 ∧ Square f ((X-C 0)*(X-C z)) M ∧
      M.natDegree + 16 = B := by
  by_cases ht : ∀ z : K, z ≠ 0 → f.rootMultiplicity z ≤ 1
  · have hc : Column P Q f J := ⟨h.monic,h.degree.symm ▸ hd,h.origin,ht,
      h.first,h.second,h.jn,h.equation⟩
    exact (hc.impossible hp hq).elim
  push Not at ht
  obtain ⟨z,hz,ho⟩ := ht
  obtain ⟨H,Q,s⟩ := h.square hp hq
  obtain ⟨t,ht⟩ := hl
  have hg := s.degree
  rw [h.degree] at hg
  have h₁ := s.order t
  have h₂ := order_le_degree Q t
  have dh : H.natDegree ≤ 2 := by omega
  have h₀ := h.origin
  have h₃ := s.order 0
  have h₄ := s.order z
  have h₅ := s.orders 0
  have h₆ := s.orders z
  have dv : (X-C 0)*(X-C z) ∣ H := by
    have hc := Residue.coprime_linear (z := 0) (v := X-C z) (by simp [hz])
    exact hc.mul_dvd (dvd_iff_isRoot.mpr ((rootMultiplicity_pos s.heavy).mp (by omega)))
      (dvd_iff_isRoot.mpr ((rootMultiplicity_pos s.heavy).mp (by omega)))
  have dt : ((X-C 0)*(X-C z)).natDegree = 2 := by
    rw [natDegree_mul (X_sub_C_ne_zero _) (X_sub_C_ne_zero _),natDegree_X_sub_C,natDegree_X_sub_C]
  obtain ⟨w,hw,he⟩ := Twisted.scalar_of_dvd s.heavy dv (dh.trans_eq dt.symm)
  have sr := s.normalize hw he
  refine ⟨z,_,hz,sr,?_⟩
  have := sr.degree
  rw [dt,h.degree] at this
  omega

end J2.Eightfold
