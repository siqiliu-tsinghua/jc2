module

public import J2.GD.Light
public import J2.Poles.Adjacent

/-! # The obstruction to a proper split on an outward face -/

@[expose] public section
noncomputable section
namespace J2.Poles
open Polynomial GD

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q : Plane K} {m n E F c : ℕ} {J : K} {w : Weight}

/-- At a light face either all roots coincide or an integral pole of
the negative clock is supported by a proper root multiplicity. -/
theorem outer_alternative (hp : 0 < (border P).natDegree)
    (hj : localJac E F P Q = MvPolynomial.C J*x K^n) (hn : J ≠ 0)
    (he : 0 < E) (hl : ((E:ℤ)+F-n)*(border P).natDegree < E)
    (hh : ∀ z : K, (border P).rootMultiplicity z ≠ (border P).natDegree) :
    (E:ℤ)+F < n ∧ ∃ z : K, 0 < (border P).rootMultiplicity z ∧
      (E:ℤ) ∣ ((n:ℤ)-E-F)*(border P).rootMultiplicity z := by
  have hb := layer_border (P := P) rfl
    (show border P ≠ 0 from fun he => by rw [he,natDegree_zero] at hp; omega) E
  rcases lt_trichotomy ((E:ℤ)+F) n with h|h|h
  · obtain ⟨N,D,ht,_⟩ := hb.negative (by decide) (by omega) hp hn hj (by omega)
    obtain ⟨z,hz,hk⟩ := ht.integral hh
    refine ⟨h,z,hz,?_⟩
    have hh' := (Int.natCast_dvd_natCast.mpr hk)
    rw [Int.toNat_of_nonneg (by omega),Nat.cast_mul,Int.toNat_of_nonneg (by omega)] at hh'
    convert hh' using 2
    ring
  · have hh' : n = E+F := by omega
    rw [hh',mul_comm] at hj
    obtain ⟨z,hz⟩ := full_of_unit hp hj (border_C _) hn
    exact (hh z hz).elim
  · obtain ⟨S,hS,_⟩ := hb.positive (by decide) (by omega) hp hn hj (by omega)
    have hs : S.natDegree ≤ 1 := by
      by_contra! hgt
      have hu := hS.degree hp hgt
      have hv := Nat.le_mul_of_pos_right (E:ℤ).toNat (by omega : 0 < S.natDegree)
      rw [← hu] at hv
      have hv' := Int.ofNat_le.mpr hv
      rw [Int.toNat_of_nonneg (by omega),Nat.cast_mul,Int.toNat_of_nonneg (by omega),
        one_mul,sub_zero] at hv'
      omega
    obtain ⟨z,hz⟩ := hS.linear_root hp hs
    exact (hh z hz).elim

/-- Read the outward face directly, without needing an a priori sharp
bound on the second component in the new direction. -/
theorem outer_pole (hj : localJac E F P Q = MvPolynomial.C J*x K^n)
    (hn : J ≠ 0) (hc : n+c = E+F)
    (h₀ : idx 0 m ∈ P.support) (hm : 0 < m) (he : E < c*m)
    (hx : 0 < w 0) (hy : 0 < w 1) (hd : w 0*E < m*w 1)
    (hp : Level w P m) (hh : ¬ ∃ z, PureRow w P m z) :
    w 1 < w 0*c ∧ ∃ z : K, 0 < (faceCol w (m*w 1) P).rootMultiplicity z ∧
      ((m:ℤ)*w 1-w 0*E) ∣ (w 0*c-w 1)*(faceCol w (m*w 1) P).rootMultiplicity z := by
  have ht := top_of_mem hp h₀ (by simp [wt_idx])
  have hf := ht.faceCol_ne hx.ne'
  have hdeg := hp.faceCol_degree h₀ hx hy
  have hq : Q ≠ 0 := by
    rintro rfl
    simp only [localJac,radial,map_zero,mul_zero,sub_zero] at hj
    exact mul_ne_zero (MvPolynomial.C_ne_zero.mpr hn)
      (pow_ne_zero _ (MvPolynomial.X_ne_zero _)) hj.symm
  obtain ⟨r,hr⟩ := top_exists w hq
  let D := ((m:ℤ)*w 1-w 0*E).toNat
  let N := r.toNat
  let S := (N:ℤ)+w 0*F
  have hD : (D:ℤ) = m*w 1-w 0*E := Int.toNat_of_nonneg (by omega)
  have hS : Bound w Q S := hr.bound.mono
    ((Int.self_le_toNat r).trans (le_add_of_nonneg_right (by positivity)))
  have hlt : (w 1-w 0*c)*m < D := by
    rw [hD]
    have hh' := mul_lt_mul_of_pos_left (show (E:ℤ) < c*(m:ℤ) by exact_mod_cast he) hx
    linear_combination hh'
  have hu : w 1-w 0*c < D := by
    by_cases h : w 1-w 0*c < 0
    · omega
    exact lt_of_le_of_lt (le_mul_of_one_le_right (by omega)
      (show 1 ≤ (m:ℤ) by omega)) hlt
  have hw : w = inward (-(w 1)) (-(w 0)) := by funext i; fin_cases i <;> simp
  have hj' := inward_source (show Bound (inward (-(w 1)) (-(w 0))) P (m*w 1) from
    by rwa [← hw]) (show Bound (inward (-(w 1)) (-(w 0))) Q S from by rwa [← hw]) hj
  have h₁ : -(w 0)*E+m*w 1 = (D:ℤ) := by rw [hD]; ring
  have h₂ : -(w 0)*F+S = (N:ℤ) := by unfold S; ring
  have h₃ : (m:ℤ)*w 1+S+ -(w 1)+ -(w 0)*n = D+(N:ℤ)-(w 1-w 0*c) := by
    unfold S
    rw [hD]
    have ht' : (n:ℤ)+c = E+F := by exact_mod_cast hc
    linear_combination -(w 0)*ht'
  rw [← hw,h₁,h₂,h₃] at hj'
  have h₄ : (D:ℤ)+N-↑((D:ℤ)+N-(w 1-w 0*c)).toNat = w 1-w 0*c := by omega
  have hb : border (reindex w (m*w 1) 1 P) = faceCol w (m*w 1) P :=
    (show Bound w P (m*w 1) from hp).border_reindex _
  have h₅ := outer_alternative (by rw [hb,hdeg]; exact hm) hj'
    (mul_ne_zero (Int.cast_ne_zero.mpr (by omega)) hn) (by omega)
    (by rw [h₄,hb,hdeg]; exact hlt)
    (by intro z hz; rw [hb,hdeg] at hz; exact hh ⟨z,full_multiplicity hf hdeg hz⟩)
  rw [hb,hD] at h₅
  refine ⟨by omega,?_⟩
  obtain ⟨z,hz,hz'⟩ := h₅.2
  exact ⟨z,hz,by convert hz' using 2; omega⟩

end J2.Poles
