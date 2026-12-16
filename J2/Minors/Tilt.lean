module

public import J2.Minors.Reflect
public import J2.Residue.Sharp

/-! # Observing a determinant at an arbitrary outward slope -/

@[expose] public section
noncomputable section
namespace J2.Minors
open Polynomial Matrix Residue Hankel Moment

variable {K : Type*} [Field K] {P Q B D : Plane K}
  {h i j m N d k l E F a b n : ℕ} {c : ℤ} {z : K}
  {I J U V : Fin h → ℕ} {M L : ℕ → K[X]} {γ u v : ℕ} {T : ℕ → Plane K}

theorem tilted (t : Residue.Table P Q D m n γ)
    (r : ∀ j, Residue.Table P (y K^j*Q) (T j) m (j+n) γ)
    (hp : Level (dir b a) P m) (he : u+a = b*γ) (N d : ℕ) :
    let H := reindex (dir b a) (m*(a:ℤ)) 1 P
    ∃ L, Table H (zoom u b (invert γ n Q)) H m N d L ∧
      ∀ j, X^(u*(m-1))*expand K b (reflected T γ m n j) = X^(u*j)*L j := by
  intro H
  have hh (j : ℕ) : ∃ g, Read H (y K^j*zoom u b (invert γ n Q)) H m N g ∧
      X^(u*(m-1))*expand K b (reflected T γ m n j) = X^(u*j)*g := by
    have h := (r j).tilt hp he (u*j+N)
    rw [t.invert_moment,map_mul,map_pow,show zoom u b (y K) = x K^u*y K from subst_y ..,
      mul_pow,← pow_mul,mul_assoc] at h
    obtain ⟨R,hr,hR⟩ := h.unpad
    refine ⟨_,⟨_,hr,rfl⟩,?_⟩
    rw [reflected,MomentOrder.back,← slice_zoom,hR,slice_x_pow_mul]
  choose L hL using hh
  exact ⟨L,fun j _ => (hL j).1,fun j => (hL j).2⟩

/-- The original table can be read at any exterior slope. This does not
require the second component to have reached its own corner at that slope. -/
theorem outside (t : Residue.Table P Q D m n γ)
    (r : ∀ j, Residue.Table P (y K^j*Q) (T j) m (j+n) γ)
    (hw : k+(m-1)*γ = n*γ) (hp : Level (dir b a) P m) (he : u+a = b*γ)
    (hb : 0 < b) (hI : ∀ r, I r ≤ d) (hJ : ∀ s, J s ≤ d)
    (hi : i+j = h*k+((∑ r, I r)+(∑ s, J s))*γ)
    (hn : (block (forward T m) I J).det.coeff i ≠ 0) (N : ℕ) :
    let H := reindex (dir b a) (m*(a:ℤ)) 1 P
    ∃ l L, Table H (zoom u b (invert γ n Q)) H m N d L ∧
      b*j+h*(u*(m-1)) = l+u*((∑ r, I r)+(∑ s, J s)) ∧
      (block L I J).det.coeff l ≠ 0 := by
  intro H
  obtain ⟨L,ht,hL⟩ := tilted t r hp he N d
  have hne : (block (reflected T γ m n) I J).det.coeff j ≠ 0 := by
    rw [← mirror r hw,← hi,coeff_reflect,revAt_le (Nat.le_add_left j i),Nat.add_sub_cancel]
    exact hn
  obtain ⟨l,hl,hb⟩ := moved (fun j _ => hL j) hI hJ hb hne
  exact ⟨l,L,ht,hl,hb⟩

end J2.Minors
