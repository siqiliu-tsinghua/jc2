module

public import J2.Local.Sector
public import J2.Univariate.Gaps

/-! # Degree bounds at the right end of a shifted sector -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2

variable {K : Type*} [Field K] {P Q : Plane K} {w : Weight}
  {E F a : ℤ} {m k u : ℕ} {f : Polynomial K} {z : K}

theorem Guides.right (h : Guides P E Q F F) (he : 0 < E) (hf : 0 < F)
    (h0 : idx 0 m ∈ P.support) (hm : 0 < m)
    (hp : Bound (axis 0) P E) (hy : Bound (axis 1) P m) : Bound (axis 0) Q F := by
  intro d hd
  rw [wt_axis]
  by_contra! hlt
  have hn := support_nonempty.mp (show P.support.Nonempty from ⟨_,h0⟩)
  have hq := support_nonempty.mp (show Q.support.Nonempty from ⟨_,hd⟩)
  have hb (v r : ℤ) (hv : 0 ≤ v) (hr : 0 < r) (hpos : ¬Bound (dir v r) P (v*E)) :
      ∃ b, Top (dir v r) P b ∧ E*v ≤ F*(b-v*E) := by
    obtain ⟨b,ht⟩ := top_exists (dir v r) hn
    obtain ⟨b',ht'⟩ := top_exists (dir v r) hq
    have htpos : v*E < b := lt_of_not_ge fun hh => hpos (ht.bound.mono hh)
    have he' := h hr htpos ht ht'
    have hh := ht'.bound _ hd
    rw [wt_dir] at hh
    rw [dir_zero] at he'
    refine ⟨b,ht,?_⟩
    rw [← he']
    apply mul_le_mul_of_nonneg_left _ he.le
    have := mul_le_mul_of_nonneg_right (show F+1 ≤ (d 0:ℤ) by omega) hv
    linear_combination this + hh + mul_nonneg (Int.natCast_nonneg (d 1)) hr.le
  let r := (F+2)*E
  have hr : 0 < r := mul_pos (by omega) he
  have hn' : ∃ n : ℕ, Bound (dir n r) P (n*E) := by
    by_contra! hh
    let v := (F*(m*r)+1).toNat
    have hv : (v:ℤ) = F*(m*r)+1 := Int.toNat_of_nonneg (by positivity)
    obtain ⟨b,ht,hb'⟩ := hb v r (by omega) hr (hh v)
    obtain ⟨t,ht',ha⟩ := ht.realized
    rw [wt_dir] at ha
    have h₁ := hp t ht'
    have h₂ := hy t ht'
    rw [wt_axis] at h₁ h₂
    have hl : b-v*E ≤ (m:ℤ)*r := by
      linear_combination ha.symm + mul_le_mul_of_nonneg_right h₁ (Int.natCast_nonneg v)
        + mul_le_mul_of_nonneg_right h₂ hr.le
    have h₃ := hb'.trans (mul_le_mul_of_nonneg_left hl hf.le)
    have := mul_le_mul_of_nonneg_right (show 1 ≤ E by omega) (Int.natCast_nonneg v)
    omega
  classical
  let n := Nat.find hn'
  have ht : Bound (dir n r) P (n*E) := Nat.find_spec hn'
  have h₁ := ht _ h0
  rw [wt_dir,idx_left,idx_right,Nat.cast_zero,zero_mul,zero_add] at h₁
  have h₂ : F+2 ≤ (n:ℤ) := le_of_mul_le_mul_right
    ((show r ≤ (m:ℤ)*r by simpa using (mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ m by omega) hr.le)).trans h₁) he
  obtain ⟨b,hb',h₃⟩ := hb (↑(n-1:ℕ)) r (by omega) hr
    (Nat.find_min hn' (show n-1 < n by omega))
  obtain ⟨t,ht',ha⟩ := hb'.realized
  have h₄ := ht _ ht'
  rw [wt_dir] at ha h₄
  rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one] at ha h₃
  have h₅ : b-((n:ℤ)-1)*E ≤ E := by
    linear_combination ha.symm + h₄ + Int.natCast_nonneg (t 0)
  have h₆ : (n:ℤ)-1 ≤ F := le_of_mul_le_mul_left (by
    rw [mul_comm E F]; exact h₃.trans (mul_le_mul_of_nonneg_left h₅ hf.le)) he
  omega

theorem faceCol_gaps (hw : 0 < w 1) (hx : w 1 < w 0) (a : ℤ) (P : Plane K) :
    Gaps 2 (faceCol w a P) := by
  intro i j hi hj hij
  obtain ⟨d,hd,he⟩ := profile_hit (i := 1) hi
  obtain ⟨t,ht,ht'⟩ := profile_hit (i := 1) hj
  have h₁ := (mem_face_iff.mp hd).2
  have h₂ := (mem_face_iff.mp ht).2
  rw [wt_pair,he] at h₁
  rw [wt_pair,ht'] at h₂
  have h₃ : (t 0:ℤ) < d 0 := lt_of_mul_lt_mul_right
    (by have := mul_lt_mul_of_pos_right (Int.ofNat_lt.mpr hij) hw; omega) (hw.le.trans hx.le)
  have h₄ : (i:ℤ)+1 < j := lt_of_mul_lt_mul_right (by
    linear_combination h₂.symm + h₁ + hx + mul_le_mul_of_nonneg_right
      (show (t 0:ℤ)+1 ≤ d 0 by omega) (hw.le.trans hx.le)) hw.le
  omega

open Polynomial in
theorem Gaps.order_at_zero [CharZero K] [IsAlgClosed K] (hh : Gaps u f)
    (hn : f ≠ 0) (hx : f.rootMultiplicity 0 < f.natDegree) :
    ∃ z : K, z ≠ 0 ∧ 0 < f.rootMultiplicity z ∧
      f.rootMultiplicity 0 + u*f.rootMultiplicity z ≤ f.natDegree := by
  obtain ⟨g,he,hg⟩ := order_factor hn 0
  have gn : g ≠ 0 := fun hz => hg (by rw [hz,Polynomial.eval_zero])
  rw [map_zero,sub_zero] at he
  have hd := congrArg natDegree he
  rw [natDegree_mul (pow_ne_zero _ X_ne_zero) gn,natDegree_X_pow] at hd
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root g (by
    rw [degree_eq_natDegree gn]
    simpa using (show g.natDegree ≠ 0 by omega))
  have hz' : z ≠ 0 := by rintro rfl; exact hg hz
  have hp := (rootMultiplicity_pos hn).mpr (show f.IsRoot z by
    rw [he,IsRoot.def,Polynomial.eval_mul,IsRoot.def.mp hz,mul_zero])
  exact ⟨z,hz',hp,hh.mass hn hz'⟩

end J2
