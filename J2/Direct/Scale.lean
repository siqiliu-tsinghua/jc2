module

public import J2.Direct.Convolution

/-! # Homogeneity, the two lowest units and the quadratic for the leading ratio -/

@[expose] public section
noncomputable section
namespace J2.Direct

variable {K : Type*} [Field K] {k i u v : ℕ} {a b c d e : ℕ → K}

theorem Rows.scale (h : Rows k a b c d e) {t : K} (ht : t ≠ 0) :
    Rows k (fun j => t*a j) (fun j => t^2*b j) (fun j => t*c j)
      (fun j => t^2*d j) (fun j => t^3*e j) := by
  refine ⟨fun hj => by rw [h.au hj,mul_zero],fun hj => by rw [h.bu hj,mul_zero],
    fun hj => by rw [h.cu hj,mul_zero],fun hj => by rw [h.du hj,mul_zero],
    fun hj => by rw [h.eu hj,mul_zero],mul_ne_zero (pow_ne_zero _ ht) h.bn,
    by rw [h.c0],by rw [h.c1,mul_zero],?_,?_,?_,?_,?_⟩
  · intro j hj
    linear_combination t*h.third j hj
  · intro j hj
    rw [mix_scale,mix_scale]
    linear_combination t^2*h.second j hj
  · intro j hj
    rw [mix_scale,mix_scale,mix_scale]
    linear_combination t^3*h.first j hj
  · intro j hj
    rw [mix_scale,mix_scale]
    linear_combination t^4*h.zero j hj
  · convert mul_ne_zero (pow_ne_zero 4 ht) h.nonzero using 1
    ring

theorem mix_top (ha : ∀ {j}, u < j → a j = 0) (hb : ∀ {j}, v < j → b j = 0)
    (hi : i+1 = u+v) (hv : 0 < v) : mix a b i = v*a u*b v := by
  rw [mix,Finset.sum_eq_single_of_mem u (Finset.mem_range.mpr (by omega))]
  · rw [← Nat.cast_add_one,show i-u+1 = v by omega]
    ring
  · intro j hj h
    rcases lt_or_gt_of_ne h with h'|h'
    · rw [hb (by omega),zero_mul,mul_zero]
    · rw [ha h',zero_mul]

variable [CharZero K]

theorem Rows.a1 (h : Rows k a b c d e) : a 1 = 0 := by
  have ht := h.third 1 (by decide)
  norm_num at ht
  exact ht

theorem Rows.low (h : Rows k a b c d e) :
    d 0 ≠ 0 ∧ b 1-a 0*a 2 ≠ 0 := by
  have hc := h.third 3 (by decide)
  have hd := h.second 2 (by decide)
  have he := h.first 1 (by decide)
  norm_num [mix,Finset.sum_range_succ,h.c0,h.a1,h.c1] at hc hd he
  have hd' : d 2 = 2*b 2 := by linear_combination (1/3)*hd - (a 0/4)*hc
  have he' : e 1 = d 0*a 2 := by linear_combination (1/2)*he - a 0*hd'
  have ht : d 0*(b 1-a 0*a 2) ≠ 0 := by
    convert h.nonzero using 1
    rw [he']; ring
  exact ⟨left_ne_zero_of_mul ht,right_ne_zero_of_mul ht⟩

def leading (k A B : K) :=
  12*(2*k+1)^2*B^2 - 12*(2*k+1)*(k+1)*B*A^2 + (k+1)*(3*k+2)*A^4

omit [CharZero K] in
theorem Rows.top (h : Rows k a b c d e) :
    leading (k:K) (a (k+1)) (b (2*k+1)) = 0 := by
  have h₁ := h.third (k+1) (by omega)
  have h₂ := h.second (2*k+1) (by omega)
  have h₃ := h.first (3*k+1) (by omega)
  have h₄ := h.zero (4*k+1) (by omega)
  rw [mix_top h.cu h.au (by omega) (by omega),mix_top h.au h.cu (by omega) (by omega)] at h₂
  rw [mix_top h.cu h.bu (by omega) (by omega),mix_top h.du h.au (by omega) (by omega),
    mix_top h.au h.du (by omega) (by omega)] at h₃
  rw [mix_top h.du h.bu (by omega) (by omega),mix_top h.au h.eu (by omega) (by omega)] at h₄
  unfold leading
  push_cast at h₁ h₂ h₃ h₄
  let A := a (k+1)
  let B := b (2*k+1)
  linear_combination 4*(4*(k:K)+1)*h₄ + 2*(4*(k:K)+1)*A*h₃ -
    2*(2*(2*(k:K)+1)*B+(k:K)*A^2)*h₂ - A*(A^2*((k:K)+1)-6*B*(2*(k:K)+1))*h₁

theorem Rows.monic (h : Rows k a b c d e) :
    ∃ a b c d e : ℕ → K, Rows k a b c d e ∧ a (k+1) = 1 := by
  have hn : a (k+1) ≠ 0 := by
    intro hz
    have hh := h.top
    rw [leading,hz] at hh
    norm_num [h.bn] at hh
    have h₀ : (2:K)*k+1 ≠ 0 := by exact_mod_cast (show 2*k+1 ≠ 0 by omega)
    simp [h₀] at hh
  exact ⟨_,_,_,_,_,h.scale (inv_ne_zero hn),inv_mul_cancel₀ hn⟩

end J2.Direct
