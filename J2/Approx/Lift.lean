module

public import J2.Approx.PowerRow

/-! # Lifting a polynomial root from the first error row

A local order estimate at every root can supply the divisibility.
At each step the correction has total degree at most the degree of
the root. For rows beyond this bound divisibility forces vanishing.
-/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2.Approx
open Residue

variable {K : Type*} [Field K] {P S T : Plane K} {m n q l : ℕ} {f : Polynomial K}

theorem vertical_bound (f : Polynomial K) : Bound (dir 1 1) (vertical f) f.natDegree := by
  intro d hd
  have hh : entry (vertical f) (d 0) (d 1) ≠ 0 := by
    rw [entry,idx_eta]; exact mem_support_iff.mp hd
  rw [← slice_coeff,slice_vertical,Polynomial.coeff_C] at hh
  split at hh
  · have := Polynomial.le_natDegree_of_ne_zero hh
    rw [wt_dir]; omega
  · contradiction

theorem correction (S W : Plane K) (hq : 0 < q) (n : ℕ) :
    ∃ Z : Plane K, (S+x K^q*W)^n = S^n+x K^q*Z ∧
      border Z = n*(border S)^(n-1)*border W := by
  induction n with
  | zero => exact ⟨0,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨Z,he,hz⟩ := ih
    refine ⟨Z*S+(S+x K^q*W)^k*W,?_,?_⟩
    · rw [pow_succ,pow_succ,he]; ring
    · rw [map_add,map_mul,map_mul,map_pow,map_add,map_mul,map_pow,border_x,zero_pow hq.ne',
        zero_mul,add_zero,hz,Nat.add_sub_cancel,Nat.cast_succ]
      cases k with
      | zero => simp
      | succ i =>
        rw [Nat.add_sub_cancel,pow_succ]
        ring

variable [CharZero K]

theorem lift_step (hn : 1 < n) (hf : f ≠ 0) (hd : f.natDegree = m)
    (hs : border S = f) (hl : Level (dir 1 1) S m)
    (he : P-S^n = x K^q*T) (hq : 0 < q) (ht : border T ≠ 0)
    (hc : q+(border T).natDegree ≤ n*m) (hv : f^(n-1) ∣ border T) :
    ∃ U, border U = f ∧ Level (dir 1 1) U m ∧ x K^(q+1) ∣ P-U^n := by
  obtain ⟨g,hg⟩ := hv
  have hg' : g ≠ 0 := fun h => ht (by rw [hg,h,mul_zero])
  rw [hg,Polynomial.natDegree_mul (pow_ne_zero _ hf) hg',Polynomial.natDegree_pow,hd,
    show n*m = (n-1)*m+m by rw [← Nat.succ_mul,show (n-1).succ = n by omega]] at hc
  let W := C (n:K)⁻¹*vertical g
  obtain ⟨Z,hZ,hz⟩ := correction S W hq n
  have hn' : (n:Polynomial K)*Polynomial.C (n:K)⁻¹ = 1 := by
    rw [← Polynomial.C_eq_natCast,← map_mul,mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)),map_one]
  have hh : border (T-Z) = 0 := by
    rw [map_sub,hz,hs,hg,show W = C (n:K)⁻¹*vertical g from rfl,
      map_mul,border_C,border_vertical]
    linear_combination -f^(n-1)*g*hn'
  refine ⟨S+x K^q*W,?_,hl.add ?_,?_⟩
  · rw [map_add,map_mul,map_pow,border_x,zero_pow hq.ne',zero_mul,add_zero,hs]
  · exact (((bound_x _ _).pow q).mul ((vertical_bound g).C_mul (n:K)⁻¹)).mono
      (by rw [dir_zero,dir_one]; omega)
  · rw [hZ,← sub_sub,he,← mul_sub,pow_succ]
    exact mul_dvd_mul_left _ (x_dvd hh)

theorem lift (hn : 1 < n) (hf : f ≠ 0) (hd : f.natDegree = m)
    (hp : border P = f^n) (hl : Level (dir 1 1) P (n*m))
    (test : ∀ {q : ℕ} {g : Polynomial K}, q < l → PowerRow n P q g →
      q+g.natDegree ≤ n*m → f^(n-1) ∣ g) :
    ∃ S, border S = f ∧ Level (dir 1 1) S m ∧ x K^l ∣ P-S^n := by
  suffices ∀ k, 0 < k → k ≤ l+1 →
      ∃ S, border S = f ∧ Level (dir 1 1) S m ∧ x K^(min l k) ∣ P-S^n by
    simpa using this (l+1) (by omega) le_rfl
  intro k hk hkn
  induction k,hk using Nat.le_induction with
  | base =>
    refine ⟨vertical f,border_vertical _,?_,?_⟩
    · simpa [Level,hd] using vertical_bound f
    · refine (pow_dvd_pow _ (min_le_right l 1)).trans ?_
      rw [pow_one]
      exact x_dvd (by rw [map_sub,hp,map_pow,border_vertical,sub_self])
  | succ j hj ih =>
    obtain ⟨S,hs,hb,hdiv⟩ := ih (by omega)
    by_cases hu : j < l
    · rw [min_eq_right hu.le] at hdiv
      rw [min_eq_right (show j+1 ≤ l by omega)]
      obtain ⟨T,he⟩ := hdiv
      by_cases ht : border T = 0
      · exact ⟨S,hs,hb,by rw [he,pow_succ]; exact mul_dvd_mul_left _ (x_dvd ht)⟩
      have hh := hb.pow n
      rw [← mul_assoc,← Nat.cast_mul] at hh
      have hw := hl.sub hh
      rw [he] at hw
      have h₁ := Bound.first_row hw ht
      exact lift_step hn hf hd hs hb he hj ht h₁ (test hu ⟨hj,ht,S,T,he,rfl⟩ h₁)
    · exact ⟨S,hs,hb,by rwa [min_eq_left (by omega : l ≤ j),← min_eq_left (by omega : l ≤ j+1)] at hdiv⟩

end J2.Approx
