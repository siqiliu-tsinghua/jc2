module

public import J2.IntegralAxis.Model
public import J2.Residue.Finite

/-! # A single cubic coordinate at the three centres of width thirteen quarters -/

@[expose] public section
noncomputable section
namespace J2.SevenEight
open MvPolynomial Residue IntegralAxis TwoRoots

variable {K : Type*} [Field K] {P Q H U V : Plane K}
    {a t b c z J : K} {e k n m i j : ℕ} {R f : Polynomial K}

def shift3 (a t b c : K) : Plane K :=
  y K+C a+C t*x K+C b*x K^2+C c*x K^3

theorem prefixes (h : Shifts 7 8 7 3 (center a P) (center a Q) U V)
    (u : Tie U V 7 8 3 13 4) :
    ∃ t b c : K, U = subst (x K) (shift3 a t b c) P ∧
      V = subst (x K) (shift3 a t b c) Q := by
  cases h with
  | refl => exact ⟨0,0,0,by simp [shift3,center],by simp [shift3,center]⟩
  | @push A B F n z path t₀ _ S hz =>
    have hn : n ≤ 3 := by have := S.after t₀ hz u; omega
    obtain ⟨d,r,rfl,rfl⟩ := Sixfold.quadratic path t₀ (by omega)
    have hn' := t₀.ap
    rcases (show n = 1 ∨ n = 2 ∨ n = 3 by omega) with rfl|rfl|rfl
    · refine ⟨d+z,r,0,?_,?_⟩
      all_goals
        simp only [shift3,OneForty.near,center,subst_subst,shiftY,map_add,map_mul,map_pow,subst_y,
          subst_x,subst_C,map_zero,pow_one]
        congr 2
        ring
    · refine ⟨d,r+z,0,?_,?_⟩
      all_goals
        simp only [shift3,OneForty.near,center,subst_subst,shiftY,map_add,map_mul,map_pow,subst_y,
          subst_x,subst_C,map_zero]
        congr 2
        ring
    refine ⟨d,r,z,?_,?_⟩
    all_goals
      simp only [shift3,OneForty.near,center,subst_subst,shiftY,map_add,map_mul,map_pow,subst_y,
        subst_x,subst_C,map_zero]
      congr 2
      ring

def cub (a t b c : K) : Polynomial K :=
  cube a t b - Polynomial.C (3*c*a⁻¹)

def model (e : ℕ) (a t b c : K) (P : Plane K) :=
  translateX t (fold (cub a t b c) (chart 3 (e*10) P))

def track (a b c : K) : Plane K :=
  C a+x K^8*(C b+x K^4*(C c+x K*y K))

def ray (a b c : K) : Plane K :=
  let S := C b+x K^4*(C c+x K*y K)
  Neg.neg (3*C a⁻¹*y K+3*C a⁻¹^2*x K^7*S*(C c+x K*y K)+C a⁻¹^3*x K^11*S^3)

theorem ray_eq (ha : a ≠ 0) (t b c : K) :
    X₀ K*embed K (ray a b c) + atPair (base K)
      ((X₀ K)⁻¹^4*embed K (track a b c)+base K t)
      (X₀ K*embed K (ray a b c)) (along (cub a t b c)) = (X₀ K)⁻¹^12 := by
  have hx := sx_ne K
  have hn := (map_ne_zero_iff (base K) (base K).injective).mpr ha
  simp only [track,ray,cub,cube,X₀,map_sub,map_add,map_mul,map_pow,map_neg,map_ofNat,at_C,at_x,
    along_X,along_C,show ∀ r : K, embed K (C r) = base K r from fun _ => rfl,
    map_inv₀,add_sub_cancel_right]
  field_simp
  ring

theorem chart_at_four (h : Bound (dir 1 1) P e) (g : Grid P 2 3 e) (a t b c : K) :
    atPair (base K) ((X₀ K)⁻¹^12) ((X₀ K)⁻¹^4*embed K (track a b c)+base K t)
      (chart 3 e P) =
      ((X₀ K)⁻¹^4)^e * embed K (zoom 13 4 (subst (x K) (shift3 a t b c) P)) := by
  have hx := sx_ne K
  have he := congrArg (atPair (base K) ((X₀ K)⁻¹^4)
    ((X₀ K)⁻¹^4*embed K (track a b c)+base K t)) (stretch g (by decide))
  rw [inflateX,at_subst,map_pow,at_x,at_y,at_reindex h _ (pow_ne_zero _ (inv_ne_zero hx)),
    dir_zero,dir_one,zpow_neg_one,inv_pow,inv_inv,zpow_natCast] at he
  rw [show 12 = 4*3 by decide,pow_mul,inv_pow]
  rw [he,zoom,subst_subst,subst_x,map_subst]
  rw [map_pow (embed K)]
  congr 3
  simp only [shift3,track,map_add,map_mul,map_pow,subst_C,subst_y,subst_x,
    show ∀ r : K, embed K (C r) = base K r from fun _ => rfl,X₀]
  field_simp
  ring

theorem tilted [CharZero K] (ha : a ≠ 0) (h : Level (dir 1 1) P (e*10))
    (g : Grid P 2 3 (e*10))
    (ht : Bound (inward 13 4) (subst (x K) (shift3 a t b c) P) (-((13:ℤ)*↑(e*3:ℕ)))) :
    Bound (dir 4 (-1)) (model e a t b c P) e := by
  have hh := chart_at_four (e := e*10) (by simpa [Level] using h) g a t b c
  have hx := sx_ne K
  have hi : Cover.readRat (dir 4 (-1)) (model e a t b c P)
      (embed K (track a b c)) (embed K (ray a b c)) =
      ((X₀ K)⁻¹^4)^(e*10) * embed K (zoom 13 4 (subst (x K) (shift3 a t b c) P)) := by
    rw [Cover.readRat,dir_zero,dir_one,neg_neg,zpow_one,
      show X₀ K^(-(4:ℤ)) = (X₀ K)⁻¹^4 by rw [zpow_neg,inv_pow]; rfl,
      model,translateX,at_subst,map_add,at_x,at_C,at_y,fold,at_subst,map_add,at_y,ray_eq ha,at_x]
    exact hh
  have hv : border (ray a b c) = Polynomial.C (-(3*a⁻¹))*Polynomial.X := by
    simp [ray,map_ofNat]
  have hw : border (track a b c) = Polynomial.C a := by simp [track]
  rw [show (13:ℤ)*↑(e*3:ℕ) = ↑(13*(e*3):ℕ) by simp] at ht
  have hz := zoom_eq (a := 13) (b := 4) ht
  refine Cover.OnAxis.bound (by decide) ha (neg_ne_zero.mpr (mul_ne_zero (by norm_num) (inv_ne_zero ha)))
    (hw ▸ Cover.OnAxis.poly _) (hv ▸ Cover.OnAxis.poly _) (p := border (reindex (inward 13 4) (-↑(13*(e*3):ℕ)) 1 (subst (x K) (shift3 a t b c) P))) ?_
  rw [hi,hz,map_mul,map_pow,zpow_natCast,← pow_mul]
  rw [show 4*(e*10) = e+13*(e*3) by omega,pow_add,inv_pow,inv_pow]
  convert Cover.OnAxis.poly _ using 1
  unfold X₀
  field_simp
  rfl

end J2.SevenEight
