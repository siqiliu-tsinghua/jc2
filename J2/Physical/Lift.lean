module

public import J2.Physical.Chart

/-! # Homogenizing the coefficients back in the original plane -/

@[expose] public section
noncomputable section
namespace J2.Physical
open Polynomial Residue Cluster

variable {K : Type*} [Field K] {P Q R A B T U V W : Plane K}
    {f g : Polynomial K} {a b d z J : K} {m n r k i j : ℕ}

def pair (d : K) := y K*(y K-MvPolynomial.C d*x K)

def lift (m : ℕ) (d : K) (p : K[X]) :=
  ∑ j ∈ Finset.range (m+1), MvPolynomial.C (p.coeff j)*x K^(m-j)*pair d^j

theorem zoom_injective : Function.Injective (zoom (K := K) 1 2) := by
  intro P Q he
  apply MvPolynomial.ext
  intro t
  rw [← idx_eta t,← entry,← entry]
  rw [← entry_zoom 1 (by decide : 0 < 2),← entry_zoom 1 (by decide : 0 < 2) Q,he]

theorem zoom_lift (d : K) (hf : f.natDegree ≤ m) :
    zoom 1 2 (lift m d f) = x K^(2*m)*plug d (vertical f) := by
  have hp : zoom 1 2 (pair d) = x K^2*square d := by
    rw [zoom,pair,map_mul,map_sub,map_mul,subst_y,subst_x,subst_C,square]
    ring
  have hx : zoom 1 2 (x K) = x K^2 := subst_x _ _
  conv_rhs => rw [f.as_sum_range_C_mul_X_pow' (n := m+1) (by omega)]
  rw [lift,map_sum,map_sum,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have he : 2*m = 2*(m-i)+2*i := by have := Finset.mem_range.mp hi; omega
  rw [map_mul,map_mul,map_pow,map_pow,hp,hx,show zoom 1 2 (MvPolynomial.C (f.coeff i)) =
      MvPolynomial.C (f.coeff i) from subst_C _ _ _,map_mul,map_pow,vertical_C,vertical_X,
    plug,map_mul,map_pow,subst_C,subst_y,mul_pow,← pow_mul,← pow_mul,he,pow_add]
  ring

theorem lift_mul (d : K) (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n) :
    lift (m+n) d (f*g) = lift m d f*lift n d g := by
  apply zoom_injective
  rw [zoom_lift d (natDegree_mul_le.trans (Nat.add_le_add hf hg)),map_mul,map_mul,
    map_mul,zoom_lift d hf,zoom_lift d hg,mul_add,pow_add]
  ring

theorem lift_sub (m : ℕ) (d : K) (f g : K[X]) :
    lift m d (f-g) = lift m d f-lift m d g := by
  simp only [lift,coeff_sub,map_sub,sub_mul,Finset.sum_sub_distrib]

theorem lift_add (m : ℕ) (d : K) (f g : K[X]) :
    lift m d (f+g) = lift m d f+lift m d g := by
  simp only [lift,coeff_add,map_add,add_mul,Finset.sum_add_distrib]

theorem lift_nat (m : ℕ) (d : K) (f : K[X]) (j : ℕ) :
    lift m d (j*f) = j*lift m d f := by
  rw [← C_eq_natCast]
  simp only [lift,coeff_C_mul]
  simp only [map_mul,map_natCast,Finset.mul_sum,mul_assoc]

theorem lift_degree (ha : (border U).eval 0 ≠ 0) (hf : f.natDegree ≤ m)
    (hk : k ≤ m) (hd : x K^k ∣ subst (x K) U (lift m d f)) :
    f.natDegree ≤ m-k := by
  by_contra! hl
  have hn := ne_zero_of_natDegree_gt (show 0 < f.natDegree by omega)
  let N := m-f.natDegree
  have hv : coeffX (subst (x K) U (lift m d f)) N = 0 :=
    coeffX_vanish hd (by unfold N; omega)
  have he : (subst (x K) U (lift m d f)) =
      x K^N*∑ j ∈ Finset.range (f.natDegree+1),
        MvPolynomial.C (f.coeff j)*x K^(f.natDegree-j)*(U*(U-MvPolynomial.C d*x K))^j := by
    rw [lift,map_sum,Finset.mul_sum]
    symm
    apply Finset.sum_subset_zero_on_sdiff (Finset.range_mono (Nat.succ_le_succ hf))
    · intro j hj
      have := Finset.mem_sdiff.mp hj
      simp only [Finset.mem_range] at this
      rw [coeff_eq_zero_of_natDegree_lt (by omega),map_zero,zero_mul,zero_mul,map_zero]
    intro j hj
    have := Finset.mem_range.mp hj
    rw [pair,map_mul,map_mul,map_pow,map_pow,map_mul,map_sub,map_mul,subst_y,subst_x,subst_C,
      subst_C,show m-j = N+(f.natDegree-j) by unfold N; omega,pow_add]
    ring
  have hz (T : Plane K) : coeffX (x K^N*T) N = border T := (coeffX_pad T N 0).trans (coeffX_zero _)
  rw [he,hz,map_sum,Finset.sum_range_succ] at hv
  rw [Finset.sum_eq_zero (fun j hj => by
    have := Finset.mem_range.mp hj
    simp [zero_pow (by omega : f.natDegree-j ≠ 0)]),zero_add] at hv
  have hu := congrArg (Polynomial.eval 0) hv
  simp [coeff_natDegree,leadingCoeff_ne_zero.mpr hn,ha] at hu

theorem rows_sum {ι : Type*} (s : Finset ι) (f : ι → Plane K) (i : ℕ) :
    coeffX (∑ j ∈ s, f j) i = ∑ j ∈ s, coeffX (f j) i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeffX,slice]
  | @insert j s hj ih => rw [Finset.sum_insert hj,Finset.sum_insert hj,coeffX_add,ih]

theorem frame_sum (h : Bound (axis 0) P (↑r)) :
    P = ∑ i ∈ Finset.range (r+1), x K^i*vertical (coeffX P i) := by
  apply MvPolynomial.ext
  intro t
  rw [← idx_eta t,← entry,← entry,← coeffX_coeff,← coeffX_coeff,rows_sum]
  simp only [coeffX_x_vertical,Finset.sum_ite_eq,Finset.mem_range]
  split
  · rfl
  · rw [h.coeffX_zero (by omega)]

namespace Frame
variable (h : Frame m r d P)
include h

theorem degrees (i : ℕ) : (coeffX (chart m r d P) i).natDegree ≤ m := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [coeffX_coeff]
  by_contra hn
  have ht := h.bounds.right _ (MvPolynomial.mem_support_iff.mpr hn)
  rw [wt_axis,idx_right] at ht
  omega

theorem identity :
    y K^r*P = ∑ i ∈ Finset.range (r+1), y K^i * lift m d (coeffX (chart m r d P) i) := by
  apply zoom_injective
  have hx : zoom 1 2 (y K) = x K*y K := by rw [zoom,subst_y,pow_one]
  have hy : plug d (x K) = x K*y K := subst_x _ _
  have hz : zoom 1 2 P = x K^(2*m-r)*focus 1 2 (2*m-r) P := by
    simpa only [focus,Nat.cast_one,one_mul] using zoom_eq (a := 1) (b := 2)
      (m := 2*m-r) (P := P) (by norm_num; exact h.edge)
  rw [map_mul,map_pow,hx,hz,show (x K*y K)^r*(x K^(2*m-r)*focus 1 2 (2*m-r) P) =
      x K^(2*m)*(y K^r*focus 1 2 (2*m-r) P) by
    rw [mul_pow,mul_mul_mul_comm (x K^r),← pow_add,Nat.add_sub_of_le h.limit],
    ← h.relation,map_sum]
  conv_lhs => rw [frame_sum h.bounds.left,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_mul,map_pow,hy,map_mul,map_pow,hx,zoom_lift d (h.degrees i)]
  ring

end Frame

end J2.Physical
