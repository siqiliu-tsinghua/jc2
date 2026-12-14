module

public import J2.IntegralAxis.Fold
public import J2.TwoRoots.Differential

/-! # Order control on the original axis after folding -/

@[expose] public section
noncomputable section
namespace J2.IntegralAxis
open MvPolynomial Residue TwoRoots

variable {K : Type*} [Field K] {P Q W U : Plane K} {p i j k l m E : ℕ} {R : Polynomial K}

def plug (W : Plane K) (R : Polynomial K) := subst W 0 (along R)

def read (p : ℕ) (W : Plane K) (R : Polynomial K) : Plane K →+* RatPlane K :=
  atPair (base K) (embed K W) ((X₀ K)⁻¹^p-embed K (plug W R))

def Width (p : ℕ) (W : Plane K) (R : Polynomial K) (P : Plane K) (i : ℕ) : Prop :=
  ∃ U : Plane K, embed K U = (X₀ K)^i * read p W R P

theorem read_along (p : ℕ) (W : Plane K) (R : Polynomial K) :
    read p W R (along R) = embed K (plug W R) := by
  suffices ∀ a b : RatPlane K, atPair (base K) (embed K W) a (along R) =
      atPair (base K) (embed K W) b (along R) by
    rw [read,plug,map_subst]; exact this _ _
  intro a b
  induction R using Polynomial.induction_on' with
  | add r s h k => rw [map_add,map_add,map_add,h,k]
  | monomial i c => simp [← Polynomial.C_mul_X_pow_eq_monomial]

theorem read_chart_zero {T : Polynomial K}
    (ha : Bound (dir 1 1) P E) (hg : Grid P (p-1) p E) (hp : 0 < p)
    (he : m = l+1) (R : Polynomial K)
    (h : Bound (inward m 1) (subst (x K) (y K+x K^2*along T) P) (-(E:ℤ))) :
    Width p (x K*along T+x K^l*y K) R (fold R (chart p E P)) 0 := by
  let V := x K^m*y K+x K^2*along T
  let W := x K*along T+x K^l*y K
  have ht := zoom_eq (a := m) (b := 1) h
  let U := reindex (inward m 1) (-(E:ℤ)) 1 (subst (x K) (y K+x K^2*along T) P)
  have hu : subst (x K) V P = x K^E*U := by
    simpa only [zoom,subst_subst,map_add,map_mul,map_pow,pow_one,subst_y,subst_x,subst_along,
      Nat.cast_one,V,U] using ht
  have hw : embed K W = (X₀ K)⁻¹*embed K V := by
    have hv : V = x K*W := by unfold V W; rw [he,pow_succ]; ring
    rw [hv,map_mul,inv_mul_cancel_left₀ (sx_ne K)]
  have he' : read p W R (y K+along R) = (X₀ K)⁻¹^p := by
    rw [map_add,read_along,read,at_y,sub_add_cancel]
  refine ⟨U,?_⟩
  change embed K U = _ * read p W R _
  rw [pow_zero,one_mul,fold]
  unfold read at he' ⊢
  rw [at_subst,he',at_x,hw,chart_at ha hg hp,hu,map_mul,map_pow,inv_pow,
    inv_mul_cancel_left₀ (pow_ne_zero E (sx_ne K))]

theorem fixed_time (p : ℕ) (i : Fin 2) :
    Differential i ((X₀ K)⁻¹^p)
      (-(p:RatPlane K)*(X₀ K)⁻¹^(p+1)*embed K (pderiv i (x K))) := by
  have hx := sx_ne K
  refine ⟨1,x K^p,by rw [map_pow]; exact pow_ne_zero _ hx,?_,?_⟩
  · rw [map_one,map_pow,inv_pow,mul_inv_cancel₀ (pow_ne_zero _ hx)]
  rw [pderiv_pow]
  simp only [map_mul,map_pow,map_natCast]
  cases p with
  | zero => simp
  | succ n =>
    simp only [Nat.add_sub_cancel,pow_succ,inv_pow,X₀,Derivation.map_one_eq_zero,map_zero]
    field_simp
    ring

def slope (W : Plane K) (R : Polynomial K) := subst W 0 (pderiv 0 (along R))

theorem fixed_shift (p : ℕ) (W : Plane K) (R : Polynomial K) (i : Fin 2) :
    Differential i ((X₀ K)⁻¹^p - embed K (plug W R))
      (-(p:RatPlane K)*(X₀ K)⁻¹^(p+1)*embed K (pderiv i (x K)) -
        embed K (slope W R)*embed K (pderiv i W)) := by
  have h := (fixed_time (K := K) p i).add (Differential.of_poly i (-plug W R))
  simpa only [plug,slope,map_neg,pderiv_subst,along_dy,map_zero,zero_mul,add_zero,map_mul,
    sub_eq_add_neg] using h

theorem Width.deriv [CharZero K] (h : Width p W R P i) (hp : 0 < p)
    (hw : pderiv 1 W = x K^l) : Width p W R (pderiv 0 P) (i+l) := by
  obtain ⟨U,hU⟩ := h
  let A := pderiv 0 W
  let B := slope W R
  let V := pderiv 1 U
  let T := x K^(p+l)*radial i U + x K^(p+1)*A*V
  refine ⟨V+B*T*C (p:K)⁻¹,?_⟩
  have ht := (Differential.of_poly 0 W).radial_read (fixed_shift p W R 0) hU
  have hv := (Differential.of_poly 1 W).vertical_read (fixed_shift p W R 1) hU
  rw [hw,show pderiv 1 (x K) = 0 by simp [x],map_zero,mul_zero,zero_sub,map_pow] at hv
  rw [show pderiv 0 (x K) = 1 by simp [x],map_one,mul_one] at ht
  have hx := sx_ne K
  have hn : (p:RatPlane K) ≠ 0 := by
    rw [← map_natCast (base K)]
    exact (map_ne_zero_iff _ (base K).injective).mpr (Nat.cast_ne_zero.mpr hp.ne')
  simp only [T,A,B,V,map_add,map_mul,map_pow,hv,ht,read,X₀]
  rw [show embed K (C (p:K)⁻¹) = (p:RatPlane K)⁻¹ from (map_inv₀ (base K) (p:K)).trans (by rw [map_natCast])]
  generalize atPair (base K) (embed K W) _ (pderiv 0 P) = Y
  generalize atPair (base K) (embed K W) _ (pderiv 1 P) = Z
  simp only [inv_pow,pow_add,pow_one]
  field_simp
  ring

theorem Width.mul (h : Width p W R P i) (k : Width p W R Q j) : Width p W R (P*Q) (i+j) := by
  obtain ⟨U,hU⟩ := h
  obtain ⟨V,hV⟩ := k
  exact ⟨U*V,by rw [map_mul,hU,hV,map_mul,pow_add,mul_mul_mul_comm]⟩

theorem Width.pow (h : Width p W R P i) (k : ℕ) : Width p W R (P^k) (i*k) := by
  obtain ⟨U,hU⟩ := h
  exact ⟨U^k,by rw [map_pow,hU,mul_pow,map_pow,← pow_mul]⟩

theorem Width.sub (h : Width p W R P i) (k : Width p W R Q i) : Width p W R (P-Q) i := by
  obtain ⟨U,hU⟩ := h
  obtain ⟨V,hV⟩ := k
  exact ⟨U-V,by rw [map_sub,hU,hV,map_sub,mul_sub]⟩

theorem Width.add (h : Width p W R P i) (k : Width p W R Q i) : Width p W R (P+Q) i := by
  obtain ⟨U,hU⟩ := h
  obtain ⟨V,hV⟩ := k
  exact ⟨U+V,by rw [map_add,hU,hV,map_add,mul_add]⟩

theorem Width.scale (h : Width p W R P i) (k : ℕ) : Width p W R ((k:Plane K)*P) i := by
  obtain ⟨U,hU⟩ := h
  exact ⟨(k:Plane K)*U,by rw [map_mul,map_natCast,hU,map_mul,map_natCast,mul_left_comm]⟩

theorem Width.of_scale [CharZero K] (h : Width p W R ((k:Plane K)*P) i) (hk : 0 < k) :
    Width p W R P i := by
  obtain ⟨U,hU⟩ := h
  refine ⟨C (k:K)⁻¹*U,?_⟩
  rw [map_mul,hU,map_mul,map_natCast,
    show embed K (C (k:K)⁻¹) = (k:RatPlane K)⁻¹ from (map_inv₀ (base K) (k:K)).trans
      (by rw [map_natCast])]
  have hn : (k:RatPlane K) ≠ 0 := by
    rw [← map_natCast (base K)]
    exact (map_ne_zero_iff _ (base K).injective).mpr (Nat.cast_ne_zero.mpr hk.ne')
  rw [mul_left_comm,inv_mul_cancel_left₀ hn]

open Cover

theorem Width.degree {f : Polynomial K} (h : Width p W R (vertical f) i) (hp : 0 < p) :
    p*f.natDegree ≤ i := by
  by_cases hf : f = 0
  · simp [hf]
  obtain ⟨U,hU⟩ := h
  let H := 1 - x K^p * plug W R
  have ha : OnAxis (embed K H) (Polynomial.C 1) := by
    simpa [H,border_x,hp.ne'] using OnAxis.poly H
  have hb : OnAxis (embed K (y K)) (Polynomial.C 1*Polynomial.X) := by
    simpa using OnAxis.poly (y K)
  have he : read p W R (vertical f) =
      readRat (dir p 0) (along f) (embed K H) (embed K (y K)) := by
    have hh : (X₀ K)⁻¹^p-embed K (plug W R) = (X₀ K)⁻¹^p*embed K H := by
      dsimp only [H,X₀]
      rw [map_sub,map_one,map_mul,map_pow,mul_sub,mul_one,inv_pow,
        inv_mul_cancel_left₀ (pow_ne_zero _ (sx_ne K))]
    rw [read,readRat,dir_zero,dir_one,zpow_neg,zpow_natCast,← inv_pow,hh]
    clear hU hf
    induction f using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add,map_add,ha,hb,map_add,map_add]
    | monomial j c => simp [← Polynomial.C_mul_X_pow_eq_monomial,X₀]
  rw [he,← zpow_natCast] at hU
  have hl := OnAxis.bound (w := dir p 0) (by simp [hp.ne']) one_ne_zero one_ne_zero ha hb
    (hU ▸ OnAxis.poly U)
  have hc : entry (along f) f.natDegree 0 ≠ 0 := by
    rw [← slice_coeff,slice_along,ite_eq_left rfl,Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr hf
  have hx := hl _ (mem_support_iff.mpr hc)
  rw [wt_dir,idx_left,idx_right,mul_zero,add_zero,mul_comm] at hx
  exact_mod_cast hx

end J2.IntegralAxis
