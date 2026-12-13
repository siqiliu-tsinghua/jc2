module

public import J2.Sixfold.Last.Rows

/-! # The leading row is a square and a cube with two distinct double clusters -/

@[expose] public section
noncomputable section
namespace J2.Sixfold.Last
open Check

variable {K : Type*} [Field K] [CharZero K] {P Q : Plane K} {σ : ℕ → K}

theorem leading (h : Laws σ) (hp : value σ (label 64) = 1) (hq : value σ (label 224) = 1)
    (hl : value σ (label 32) ≠ 0) :
    ∃ z : K, z ≠ 0 ∧ value σ (label 48) = 4*z ∧ value σ (label 32) = 4*z^2 ∧
    value σ (label 208) = 6*z ∧ value σ (label 192) = 12*z^2 ∧
    value σ (label 176) = 8*z^3 := by
  have h₉ := h.solution 0 9
  have h₈ := h.solution 0 8
  have h₇ := h.solution 0 7
  have h₆ := h.solution 0 6
  rw [show system 0 9 = [(label 48,label 224,12),(label 64,label 208,-8)] by decide +kernel] at h₉
  rw [show system 0 8 = [(label 32,label 224,24),(label 48,label 208,4),
    (label 64,label 192,-16)] by decide +kernel] at h₈
  rw [show system 0 7 = [(label 32,label 208,16),(label 48,label 192,-4),
    (label 64,label 176,-24)] by decide +kernel] at h₇
  rw [show system 0 6 = [(label 32,label 192,8),(label 48,label 176,-12)] by decide +kernel] at h₆
  norm_num [rowValue,hp,hq] at h₉ h₈ h₇ h₆
  let z := value σ (label 48)/4
  have hz : value σ (label 48) = 4*z := by unfold z; ring
  have h₅ : value σ (label 208) = 6*z := by rw [hz] at h₉; linear_combination -h₉/8
  have h₄ : value σ (label 192) = 3*value σ (label 32)/2+6*z^2 := by
    rw [hz,h₅] at h₈
    linear_combination -h₈/16
  have h₃ : value σ (label 176) = 3*value σ (label 32)*z-4*z^3 := by
    rw [hz,h₅,h₄] at h₇
    linear_combination -h₇/24
  have h₂ : value σ (label 32) = 4*z^2 := by
    rw [hz,h₄,h₃] at h₆
    apply sub_eq_zero.mp
    apply eq_zero_of_pow_eq_zero (n := 2)
    linear_combination h₆/12
  rw [h₂] at hl h₄ h₃
  refine ⟨z,by intro he; simp [he] at hl,hz,h₂,h₅,?_,?_⟩
  · rw [h₄]; ring
  · rw [h₃]; ring

structure Normal (σ : ℕ → K) : Prop extends Laws σ where
  p₄ : value σ (label 64) = 1
  p₃ : value σ (label 48) = 4
  p₂ : value σ (label 32) = 4
  q₆ : value σ (label 224) = 1
  q₅ : value σ (label 208) = 6
  q₄ : value σ (label 192) = 12
  q₃ : value σ (label 176) = 8

theorem normalize (h : Pair P Q) (hp : entry P 0 4 = 1) (hq : entry Q 0 6 = 1) :
    ∃ σ, Normal (K := K) σ := by
  have ap (F G : Plane K) (j : ℕ) (hj : j < 8) :
      value (values F G) (label (16*j)) = entry F 0 j := left (i := 0) (by decide) hj
  have aq (F G : Plane K) (j : ℕ) (hj : j < 8) :
      value (values F G) (label (128+16*j)) = entry G 0 j := right (i := 0) (by decide) hj
  obtain ⟨z,hz,h₁,h₂,h₃,h₄,h₅⟩ := leading h.laws
    ((ap _ _ 4 (by decide)).trans hp) ((aq _ _ 6 (by decide)).trans hq)
    ((ap _ _ 2 (by decide)).symm ▸ h.left.first)
  have hs := h.scale (inv_ne_zero (pow_ne_zero 4 hz)) (inv_ne_zero (pow_ne_zero 6 hz)) hz
  refine ⟨_,hs.laws,(ap _ _ 4 (by decide)).trans ?_,(ap _ _ 3 (by decide)).trans ?_,
    (ap _ _ 2 (by decide)).trans ?_,(aq _ _ 6 (by decide)).trans ?_,(aq _ _ 5 (by decide)).trans ?_,
    (aq _ _ 4 (by decide)).trans ?_,(aq _ _ 3 (by decide)).trans ?_⟩
  · simp [entry_dilate,hp,hz]
  · rw [entry_dilate,← ap P Q 3 (by decide),show 16*3 = 48 by decide,h₁]; field_simp
  · rw [entry_dilate,← ap P Q 2 (by decide),show 16*2 = 32 by decide,h₂]; field_simp
  · simp [entry_dilate,hq,hz]
  · rw [entry_dilate,← aq P Q 5 (by decide),show 128+16*5 = 208 by decide,h₃]; field_simp
  · rw [entry_dilate,← aq P Q 4 (by decide),show 128+16*4 = 192 by decide,h₄]; field_simp
  · rw [entry_dilate,← aq P Q 3 (by decide),show 128+16*3 = 176 by decide,h₅]; field_simp

theorem Pair.normal (h : Pair P Q) : ∃ σ, Normal (K := K) σ := by
  have hp : entry P 0 4 ≠ 0 := h.left.last
  have hq : entry Q 0 6 ≠ 0 := h.right.last
  exact normalize (h.scale (inv_ne_zero hp) (inv_ne_zero hq) one_ne_zero)
    (by simp [entry_dilate,hp]) (by simp [entry_dilate,hq])

end J2.Sixfold.Last
