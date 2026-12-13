module

public import J2.Approx.Lift

/-! # Weighted degree control during finite lifting of a power -/

@[expose] public section
noncomputable section
namespace J2.Approx
open MvPolynomial Residue

variable {K : Type*} [Field K] {P : Plane K} {f : Polynomial K} {m n l : ℕ} {γ : ℤ}

theorem vertical_level (hγ : 0 ≤ γ) (f : Polynomial K) :
    Level (dir 1 γ) (vertical f) f.natDegree := by
  intro d hd
  have hh : entry (vertical f) (d 0) (d 1) ≠ 0 := by
    rw [entry,idx_eta]; exact mem_support_iff.mp hd
  rw [← slice_coeff,slice_vertical,Polynomial.coeff_C] at hh
  split at hh
  · rename_i he
    rw [wt_dir,dir_one,he,Nat.cast_zero,zero_mul,zero_add]
    exact mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (Polynomial.le_natDegree_of_ne_zero hh)) hγ
  · contradiction

theorem lift_bounded [CharZero K] (hn : 1 < n) (hf : f ≠ 0) (hd : f.natDegree = m)
    (hp : border P = f^n) (hγ : 0 ≤ γ) (hl : Level (dir 1 γ) P (n*m))
    (test : ∀ {q : ℕ} {g : Polynomial K}, q < l → PowerRow n P q g → f^(n-1) ∣ g) :
    ∃ S, border S = f ∧ Level (dir 1 γ) S m ∧ x K^l ∣ P-S^n := by
  induction l with
  | zero => exact ⟨vertical f,border_vertical _,hd ▸ vertical_level hγ f,by simp⟩
  | succ j ih =>
    obtain ⟨S,hs,hb,T,he⟩ := ih fun h => test (by omega : _ < j+1)
    by_cases hj : j = 0
    · subst j
      exact ⟨S,hs,hb,by rw [pow_one]; exact x_dvd (by rw [map_sub,hp,map_pow,hs,sub_self])⟩
    by_cases ht : border T = 0
    · exact ⟨S,hs,hb,by rw [he,pow_succ]; exact mul_dvd_mul_left _ (x_dvd ht)⟩
    obtain ⟨g,hg⟩ := test (Nat.lt_succ_self _) ⟨by omega,ht,S,T,he,rfl⟩
    have hw : (j:ℤ)+g.natDegree*γ ≤ m*γ := by
      have hh := hb.pow n
      rw [← mul_assoc,← Nat.cast_mul] at hh
      have hl' := hl.sub hh
      rw [he] at hl'
      have ht' : entry (x K^j*T) j (border T).natDegree ≠ 0 := by
        rw [entry_row,Polynomial.coeff_natDegree]; exact Polynomial.leadingCoeff_ne_zero.mpr ht
      have hd' := hl' _ (mem_support_iff.mpr ht')
      have hg' : g ≠ 0 := fun hz => ht (by rw [hg,hz,mul_zero])
      rw [wt_dir,idx_left,idx_right,dir_one,hg,Polynomial.natDegree_mul (pow_ne_zero _ hf) hg',
        Polynomial.natDegree_pow,hd,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,
        Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one] at hd'
      linear_combination hd'
    let W := C (n:K)⁻¹*vertical g
    obtain ⟨Z,hZ,hz⟩ := correction S W (by omega : 0 < j) n
    have hn' : (n:Polynomial K)*Polynomial.C (n:K)⁻¹ = 1 := by
      rw [← Polynomial.C_eq_natCast,← map_mul,mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)),map_one]
    have hh : border (T-Z) = 0 := by
      rw [map_sub,hz,hs,hg,show W = C (n:K)⁻¹*vertical g from rfl,
        map_mul,border_C,border_vertical]
      linear_combination -f^(n-1)*g*hn'
    refine ⟨S+x K^j*W,?_,hb.add ?_,?_⟩
    · rw [map_add,map_mul,map_pow,border_x,zero_pow hj,zero_mul,add_zero,hs]
    · exact (((bound_x _ _).pow j).mul ((vertical_level hγ g).C_mul (n:K)⁻¹)).mono
        (by rw [dir_zero,dir_one,mul_one]; exact hw)
    · rw [hZ,← sub_sub,he,← mul_sub,pow_succ]
      exact mul_dvd_mul_left _ (x_dvd hh)

end J2.Approx
