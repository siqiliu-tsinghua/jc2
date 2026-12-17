module

public import J2.GD.Simple34

/-! # Fifth and second powers of the numerator beyond the first jet -/

@[expose] public section
noncomputable section
namespace J2.Simple34
open Polynomial GD

variable {K : Type*} [Field K] [CharZero K] {A B R : K[X]} {u L v : K}

variable {f g : K[X]} {p j d : ℕ}

theorem linear (h : Terminal 3 4 1 3 2 A B f g u L) :
    ∃ a : K, f = 1+3*(C a*X) ∧ g = 1+4*(C a*X) ∧ 36*u^7*a^2 = L := by
  have hf : f.natDegree ≤ 1 := by have := h.small.low; omega
  have hg : g.natDegree ≤ 1 := by have := h.large.low; omega
  have h₁ := h.jet.first_coeff (by decide)
  have hh := h.high hf hg rfl rfl
  norm_num at h₁ hh
  rw [eq_div_iff (by simp [h.unit])] at hh
  let a := f.coeff 1/3
  have he : f.coeff 1 = 3*a := by unfold a; ring
  have he' : g.coeff 1 = 4*a := by linear_combination h₁/3+4*he/3
  refine ⟨a,?_,?_,?_⟩
  · rw [eq_X_add_C_of_natDegree_le_one hf,h.small.base,he,map_mul,map_one,map_ofNat]
    ring
  · rw [eq_X_add_C_of_natDegree_le_one hg,h.large.base,he',map_mul,map_one,map_ofNat]
    ring
  rw [he,he'] at hh
  linear_combination hh

omit [CharZero K] in
theorem residue (h : Terminal 3 4 1 3 2 A B f g u L) (l : K[X])
    (hj : 0 < j) (hd : 0 < d) (he : j*(3*1)+3*d = p*(4*1)+1)
    (hR : R.degree < ↑(j*(3*1):ℕ))
    (hr : R.coeff (j*(3*1)-1) = v*(A^j).coeff (j*(3*1)))
    (ht : A^j ∣ B^p-R) (hl : Agree (d+1) (g^p) (f^j*l)) :
    (u^4)^p*l.coeff d = v*(u^3)^j := by
  have hh : (A^j).coeff (j*(3*1)) = (u^3)^j := by
    rw [← h.da,← natDegree_pow,coeff_natDegree,leadingCoeff_pow,← coeff_natDegree,h.da,h.leadA]
  rw [hh] at hr
  exact ((h.small.pow h.da.le j).residue_coeff (h.large.pow h.db.le p)
    (by rw [natDegree_pow,h.da]) (by rw [natDegree_pow,h.db])
    (Nat.mul_pos hj (by decide)) he (by decide) hd hR ht hl).trans hr

theorem fifth (h : EndForm 3 4 1 3 A B u L) (hn : L ≠ 0)
    (hd : R.degree < 9) (hr : R.coeff 8 = v*(A^3).coeff 9) (ht : A^3 ∣ B^5-R) :
    36^2*v*u^3 = -25*L^2 := by
  obtain ⟨f,g,t⟩ := h.compress hn (by decide) (by decide) (by decide) (q := 2) rfl
  obtain ⟨a,hf,hg,he⟩ := linear t
  let x := C a*X
  let l := 1+11*x+34*x^2+10*x^3-25*x^4
  have hl : l.coeff 4 = -25*a^4 := by
    unfold l x
    simp only [coeff_add,coeff_sub,← C_ofNat,coeff_C_mul,mul_pow,← map_pow,
      coeff_X_pow,coeff_X,coeff_one]
    norm_num
  have hv := residue t l (p := 5) (j := 3) (d := 4)
    (by decide) (by decide) rfl hd hr ht (by
      refine ⟨C a^5*(61+405*x+675*x^2),?_⟩
      rw [hf,hg]
      unfold l x
      ring)
  rw [hl] at hv
  rw [← he]
  apply mul_left_cancel₀ (pow_ne_zero 9 t.unit)
  linear_combination -36^2*u^3*hv

theorem second (h : EndForm 3 4 1 3 A B u L) (hn : L ≠ 0)
    (hd : R.degree < 3) (hr : R.coeff 2 = v*A.coeff 3) (ht : A ∣ B^2-R) :
    36*v*u^2 = L := by
  obtain ⟨f,g,t⟩ := h.compress hn (by decide) (by decide) (by decide) (q := 2) rfl
  obtain ⟨a,hf,hg,he⟩ := linear t
  let x := C a*X
  let l := 1+5*x+x^2
  have hl : l.coeff 2 = a^2 := by
    unfold l x
    simp only [coeff_add,← C_ofNat,coeff_C_mul,mul_pow,← map_pow,
      coeff_X_pow,coeff_X,coeff_one]
    norm_num
  have hv := residue t l (p := 2) (j := 1) (d := 2) (v := v)
    (by decide) (by decide) rfl hd (by simpa using hr) (by simpa using ht) (by
      refine ⟨-3*C a^3,?_⟩
      rw [hf,hg]
      unfold l x
      ring)
  rw [hl] at hv
  rw [← he]
  apply mul_left_cancel₀ (pow_ne_zero 3 t.unit)
  linear_combination -36*u^2*hv

end J2.Simple34
