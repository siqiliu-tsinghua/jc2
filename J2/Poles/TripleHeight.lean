module

public import J2.Poles.OuterClock
public import J2.Poles.Cap
public import J2.Local.Right

/-! # No early split at height three times the exterior degree -/

@[expose] public section
noncomputable section
namespace J2.Poles
open Polynomial

variable {K : Type*} [Field K] {P Q : Plane K} {E F m n : ℕ}
  {w : Weight} {A : ℤ} {J : K}

theorem nonintegral_gap (hw : ¬ w 0 ∣ w 1) : Gaps 2 (faceCol w A P) := by
  intro i j hi hj hij
  by_contra! h
  have he : j = i+1 := by omega
  obtain ⟨d,hd,hd'⟩ := profile_hit (i := 1) hi
  obtain ⟨t,ht,ht'⟩ := profile_hit (i := 1) hj
  have h₁ := (mem_face_iff.mp hd).2
  have h₂ := (mem_face_iff.mp ht).2
  rw [wt_pair,hd'] at h₁
  rw [wt_pair,ht',he,Nat.cast_add,Nat.cast_one] at h₂
  exact hw ⟨(d 0:ℤ)-t 0,by linear_combination h₂-h₁⟩

theorem Sector.pure [CharZero K] [IsAlgClosed K] (h : Sector P m E)
    (hj : localJac E F P Q = MvPolynomial.C J*x K^n) (hn : J ≠ 0)
    (hc : n+3 = E+F) (hx : 0 < w 0) (hy : w 0 < w 1) (hp : Level w P m) :
    ∃ z : K, PureRow w P m z := by
  have he := h.ep
  have ht := h.triple
  have hd : w 0*E < m*w 1 := by
    rw [ht,Nat.cast_mul,Nat.cast_ofNat]
    have h₁ := mul_lt_mul_of_pos_right hy (Nat.cast_pos.mpr he : (0:ℤ) < E)
    linear_combination h₁ + 2*mul_pos (hx.trans hy) (Nat.cast_pos.mpr he : (0:ℤ) < E)
  have htop := top_of_mem hp h.vertex (by simp [wt_idx])
  have hf := htop.faceCol_ne hx.ne'
  have hdeg := hp.faceCol_degree h.vertex hx (hx.trans hy)
  by_contra hh
  obtain ⟨hu,z,hz,hdiv⟩ := outer_pole hj hn hc h.vertex (by omega) (by omega)
    hx (hx.trans hy) hd hp hh
  let f := faceCol w (m*w 1) P
  have h₁ (z : K) : E ∣ f.rootMultiplicity z := h.orders (hx.trans hy) hx.ne' hd htop z
  have hlt : f.rootMultiplicity z < m := lt_of_le_of_ne
    ((order_le_degree f z).trans_eq hdeg) (fun hz => hh ⟨z,full_multiplicity hf hdeg hz⟩)
  obtain ⟨u,heq⟩ := h₁ z
  have h₂ : u < 3 := by
    rw [ht,mul_comm 3,heq] at hlt
    exact Nat.lt_of_mul_lt_mul_left hlt
  have h₃ : 0 < u := Nat.pos_of_mul_pos_left (heq ▸ (show 0 < f.rootMultiplicity z from hz))
  have h₄ : 3*w 1-w 0 ∣ (w 0*3-w 1)*(u:ℤ) := by
    apply (mul_dvd_mul_iff_left (Nat.cast_ne_zero.mpr he.ne' : (E:ℤ) ≠ 0)).mp
    change (m*w 1-w 0*E) ∣ (w 0*↑(3:ℕ)-w 1)*↑(f.rootMultiplicity z) at hdiv
    rw [ht,heq,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat] at hdiv
    convert hdiv using 1 <;> ring
  have h₅ := Int.le_of_dvd (mul_pos (by simp at hu; omega) (Nat.cast_pos.mpr h₃)) h₄
  interval_cases u
  · simp at h₅; omega
  · norm_num at h₅
    have hh' : ¬ w 0 ∣ w 1 := by
      rintro ⟨r,hr⟩
      have h₇ : 1 < r := lt_of_mul_lt_mul_left (by rw [mul_one,← hr]; exact hy) hx.le
      have := mul_le_mul_of_nonneg_left (show 2 ≤ r by omega) hx.le
      omega
    have hg : Gaps 2 f := nonintegral_gap hh'
    by_cases hz' : z = 0
    · rw [hz'] at hlt heq
      obtain ⟨y,hy',h₇,h₈⟩ := hg.order_at_zero hf (hlt.trans_eq hdeg.symm)
      have := Nat.le_of_dvd h₇ (h₁ y)
      change f.natDegree = _ at hdeg
      omega
    have := hg.order_bound hz'
    change f.natDegree = _ at hdeg
    omega

end J2.Poles
