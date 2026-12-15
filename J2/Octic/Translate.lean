module

public import J2.Octic.Divide
public import J2.GD.Jet.Theta

/-! # Orders on the two arcs through the quadruple roots -/

@[expose] public section
noncomputable section
namespace J2.Octic
open Polynomial Residue

variable {K : Type*} [Field K] {P Q S : Plane K} {z : K}
  {a b c d e l s w : Polynomial K}

def atRoot (w : Polynomial K) := subst (x K) (y K + along w)

theorem translate {U V : Plane K} (h : Shifts 4 5 11 1 (center z P) Q U V) :
    ∃ w : Polynomial K, w.eval 0 = z ∧ U = atRoot w P := by
  induction h with
  | refl => exact ⟨C z,by simp,by simp [center,atRoot]⟩
  | @push _ _ _ i t _ ht _ _ _ ih =>
    obtain ⟨w,hw,rfl⟩ := ih
    refine ⟨w + C t * X^i,by simp [hw,zero_pow ht.ap.ne'],?_⟩
    simp only [atRoot,subst_subst,subst_x,map_add,subst_y,subst_along,shiftY,map_mul,
      along_C,map_pow,along_X]
    rw [add_right_comm,add_assoc]

theorem arc [CharZero K] [IsAlgClosed K] (h : Raw P Q)
    (hz : z ≠ 0) (hp : Starts (center z P) 4) (hq : Starts (center z Q) 5) :
    ∃ w : Polynomial K, w.eval 0 = z ∧ Bound (inward 11 4) (atRoot w P) (-44) := by
  have hj := unit h hz
  have g : Perturbed (center z P) (center z Q) 4 5 4 22 :=
    ⟨by decide,by decide,by decide,hp,hq,by obtain ⟨W,hw,_⟩ := hj; exact ⟨W,hw⟩⟩
  obtain ⟨U,V,path,_,h₁,_⟩ := g.reach (by decide : 0 < 11) (by decide : 0 < 4)
    (by decide) (by decide)
  obtain ⟨w,hw,rfl⟩ := translate path
  exact ⟨w,hw,h₁⟩

theorem order {m i j : ℕ} (h : Bound (inward 11 (m:ℤ)) P (-44))
    (hij : ∀ k : ℕ, k < i → m*k + 11*j < 44) : X^i ∣ slice P j := by
  apply X_pow_dvd_iff.mpr
  intro k hk
  rw [slice_coeff]
  by_contra hn
  have hh := h _ (MvPolynomial.mem_support_iff.mpr hn)
  rw [wt_inward,idx_left,idx_right] at hh
  have := hij k hk
  zify at this
  omega

theorem fourth_cube (h r : Polynomial K) :
    slice ((y K^2 + along r*y K + along h)^4) 3 = (4*r^3+12*r*h)*h := by
  have hy (j : ℕ) : slice (y K) j = if 1 = j then 1 else 0 := by
    simpa using slice_y_pow (K := K) 1 j
  rw [show ∀ R : Plane K, R^4 = R^2*R^2 by intro; ring]
  norm_num [sq,slice_mul,Finset.sum_range_succ,slice_add,slice_along,hy]
  ring

theorem first_two (r h : Polynomial K) :
    let T := y K^2 + along r*y K + along h
    let U := T^4 + x K^7 * tail T a b c d e
    slice U 0 = h^4 + X^7*(a*h^2+b*h+c) ∧
    slice U 1 = 4*r*h^3 + X^7*(2*a*r*h+b*r+d*h+e) := by
  have hy (j : ℕ) : slice (y K) j = if 1 = j then 1 else 0 := by
    simpa using slice_y_pow (K := K) 1 j
  dsimp only
  rw [slice_add,slice_x_pow_mul,slice_add,slice_x_pow_mul,
    show ∀ R : Plane K, R^4 = R^2*R^2 by intro; ring]
  norm_num [tail,sq,slice_mul,Finset.sum_range_succ,slice_add,slice_along,hy]
  constructor <;> ring

theorem Division.shift (g : Division P S a b c d e) (w : Polynomial K) :
    atRoot w P = (atRoot w S)^4 +
        x K^7 * tail (atRoot w S) a (b+d*w) (c+e*w) d e := by
  rw [g.eq]
  simp only [atRoot,tail,map_add,map_mul,map_pow,subst_x,subst_y,subst_along]
  ring

theorem shift_quad (he : S = y K^2 + along l * y K + along s) (w : Polynomial K) :
    atRoot w S = y K^2 + along (l+2*w) * y K + along (s+l*w+w^2) := by
  rw [he]
  simp only [atRoot,map_add,map_mul,map_pow,map_ofNat,subst_y,subst_along]
  ring

variable [CharZero K]

structure Values (r h b c e : Polynomial K) (k m n : ℕ) : Prop where
  base : X^k ∣ h
  unit : r.eval 0 ≠ 0
  linear : X^m ∣ b*r+e
  const : ∀ i : ℕ, i ≤ n → (∃ t : ℕ, i ≤ k+t ∧ X^t ∣ b) → X^i ∣ c

omit [CharZero K] in
theorem unpad {f g : Polynomial K} {n : ℕ}
    (hf : X^(7+n) ∣ f) (hu : X^(7+n) ∣ f + X^7 * g) : X^n ∣ g := by
  rw [pow_add] at hu hf
  exact (mul_dvd_mul_iff_left (pow_ne_zero 7 X_ne_zero)).mp ((dvd_add_right hf).mp hu)

theorem values {r h : Polynomial K} {k m n : ℕ}
    (hr : r.eval 0 ≠ 0) (hh : h.eval 0 = 0)
    (he : P = S^4 + x K^7 * tail S a b c d e)
    (hs : S = y K^2 + along r*y K + along h)
    (h₀ : X^(7+n) ∣ slice P 0) (h₁ : X^(7+m) ∣ slice P 1) (h₃ : X^k ∣ slice P 3)
    (hk : k ≤ 7) (hm : m ≤ k) (hn : n ≤ 2*k)
    (hm' : 7+m ≤ k*3) (hn' : 7+n ≤ k*4) : Values r h b c e k m n := by
  rw [he,hs] at h₀ h₁ h₃
  rw [slice_add,slice_x_pow_mul,fourth_cube] at h₃
  have hd : X^k ∣ h := by
    have hhp : (4*r^3+12*r*h).eval 0 ≠ 0 := by simp [hh,hr]
    exact (GD.xpow_cancel hhp).mp ((dvd_add_left (dvd_mul_of_dvd_left
      (pow_dvd_pow _ hk) _)).mp h₃)
  obtain ⟨p,q⟩ := first_two (a := a) (b := b) (c := c) (d := d) (e := e) r h
  rw [p] at h₀
  rw [q] at h₁
  have ph (i j : ℕ) (hij : i ≤ k*j) : X^i ∣ h^j :=
    (pow_dvd_pow _ hij).trans (by rw [pow_mul]; exact pow_dvd_pow_of_dvd hd _)
  have u := unpad (ph _ _ hn') h₀
  have v := unpad (dvd_mul_of_dvd_right (ph _ _ hm') _) h₁
  refine ⟨hd,hr,?_,?_⟩
  · have hdm := (pow_dvd_pow _ hm).trans hd
    rw [show 2*a*r*h+b*r+d*h+e = (2*a*r+d)*h+(b*r+e) by ring] at v
    exact (dvd_add_right (dvd_mul_of_dvd_right hdm _)).mp v
  · rintro i hi ⟨t,ht,hb⟩
    refine (dvd_add_right (dvd_add (dvd_mul_of_dvd_right (ph i 2 (by omega)) _) ?_)).mp
      ((pow_dvd_pow _ hi).trans u)
    exact (pow_dvd_pow _ (show i ≤ t+k by omega)).trans (by rw [pow_add]; exact mul_dvd_mul hb hd)

end J2.Octic
