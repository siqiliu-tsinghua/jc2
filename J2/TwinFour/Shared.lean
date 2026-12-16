module

public import J2.TwinFour.Primitive

/-! # Two affine positions force a common coefficient at each of the first two drops -/

@[expose] public section
noncomputable section
namespace J2.TwinFour
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] {P Q H T U V W R A B L M N : Plane K}
    {z w α β a b s t u v c d e l p q r J : K} {f g h F G D : K[X]} {i j k m n : ℕ}

/-- A pair of affine coordinates with two distinct slopes. -/
def linear (z l : K) := y K-MvPolynomial.C z-MvPolynomial.C l*x K

theorem linear_bound (z l : K) : Bound ordinary (linear z l) 1 :=
  ((bound_y K ordinary).sub ((bound_C ordinary z).mono (by decide))).sub
    ((bound_x K ordinary).C_mul l)

theorem frame_linear (z l : K) : frame z l (linear z l) = y K := by
  simp [frame,center,shiftY,linear]

theorem frame_pow (z l : K) (m : ℕ) (Q : Plane K) :
    Bound (inward 3 2) (frame z l (linear z l^m*Q)) (-((3:ℤ)*m)) ∧
    ∀ i j, j < m → entry (frame z l (linear z l^m*Q)) i j = 0 := by
  have he : frame z l (linear z l^m*Q) = y K^m*frame z l Q := by
    rw [← frame_linear z l]
    simp only [frame,center,map_mul,map_pow]
  rw [he]
  constructor
  · have hh : Bound (inward 3 2) (frame z l Q) 0 := by intro d _;rw [wt_inward];omega
    exact (((bound_y K (inward 3 2)).pow m).mul hh).mono (by rw [inward_one];omega)
  intro i j hj
  rw [← coeffX_coeff,coeffX,map_mul,map_pow,subst_y,slice_x_pow_mul]
  exact X_pow_dvd_iff.mp (dvd_mul_right _ _) _ hj

theorem frame_row (z l : K) (h : ∀ j < i, coeffX P j = 0) :
    coeffX (frame z l P) i = (coeffX P i).comp (X+C z) := by
  have hd : x K^i ∣ P := by
    apply x_pow_dvd
    intro d hd
    by_contra! hn
    have he := congrArg (fun f : K[X] => f.coeff (d 1)) (h (d 0) hn)
    rw [coeffX_coeff,coeff_zero,entry,idx_eta] at he
    exact MvPolynomial.mem_support_iff.mp hd he
  obtain ⟨R,rfl⟩ := hd
  have hw : frame z l (x K^i*R) = x K^i*frame z l R := by simp [frame,center]
  have hp (T : Plane K) : coeffX (x K^i*T) i = border T := by
    simpa using coeffX_pad T i 0
  rw [hw,hp,hp,frame_border]

structure Shared (P : Plane K) (m : ℕ) (z l w r : K) : Prop where
  ne : z ≠ w
  bound : Bound ordinary P (2*m)
  left : Bound (inward 3 2) (frame z l P) (-((3:ℤ)*m))
  right : Bound (inward 3 2) (frame w r P) (-((3:ℤ)*m))

theorem Shared.degree (h : Shared P m z l w r) (hi : i ≤ 2*m) :
    (coeffX P i).natDegree ≤ 2*m-i := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro j hj
  rw [coeffX_coeff]
  by_contra hn
  have hd := h.bound _ (MvPolynomial.mem_support_iff.mpr hn)
  rw [wt_ordinary,degree_pair,idx_left,idx_right] at hd
  omega

theorem frame_divisor
    (hp : Bound (inward 3 2) (frame z l P) (-((3:ℤ)*m)))
    (hi : ∀ j < i, coeffX P j = 0) (hk : 2*i+3*k ≤ 3*m+2) :
    (X-C z)^k ∣ coeffX P i := by
  rw [X_sub_C_pow_dvd_iff,← frame_row z l hi,X_pow_dvd_iff]
  intro j hj
  rw [coeffX_coeff]
  by_contra hn
  have hd := hp _ (MvPolynomial.mem_support_iff.mpr hn)
  rw [wt_inward,idx_left,idx_right] at hd
  omega

theorem Shared.divisor (h : Shared P m z l w r)
    (hi : ∀ j < i, coeffX P j = 0) (hk : 2*i+3*k ≤ 3*m+2) :
    (X-C z)^k*(X-C w)^k ∣ coeffX P i := by
  have hc := coprime_linear (z := z) (v := X-C w) (by simp [sub_ne_zero.mpr h.ne])
  exact hc.pow.mul_dvd (frame_divisor h.left hi hk) (frame_divisor h.right hi hk)

theorem product_degree (z w : K) (k : ℕ) :
    ((X-C z)^k*(X-C w)^k).natDegree = 2*k := by
  rw [((monic_X_sub_C z).pow k).natDegree_mul ((monic_X_sub_C w).pow k),natDegree_pow,
    natDegree_pow,natDegree_X_sub_C,natDegree_X_sub_C]
  omega

theorem Shared.factor (h : Shared P m z l w r)
    (hi : ∀ j < i, coeffX P j = 0) (hk : 2*i+3*k ≤ 3*m+2) (hn : 2*k+i = 2*m) :
    coeffX P i = C ((coeffX P i).coeff (2*k))*((X-C z)^k*(X-C w)^k) :=
  tight (((monic_X_sub_C z).pow k).mul ((monic_X_sub_C w).pow k)) (product_degree z w k)
    ((h.degree (i := i) (by omega)).trans (by omega)) (h.divisor hi hk)

theorem Shared.front (h : Shared P m z l w r) :
    border P = C ((border P).coeff (2*m))*((X-C z)^m*(X-C w)^m) := by
  simpa only [coeffX_zero] using h.factor (i := 0) (k := m) (by intros;omega) (by omega) rfl

theorem Shared.flat (h : Shared P (m+1) z l w r) (he : border P = 0) :
    ∀ i < 2, coeffX P i = 0 := by
  intro i hi
  have h₀ : coeffX P 0 = 0 := by rw [coeffX_zero,he]
  interval_cases i
  · exact h₀
  by_contra hn
  have hd := h.divisor (i := 1) (k := m+1) (by intro j hj;interval_cases j;exact h₀) (by omega)
  have hh := natDegree_le_of_dvd hd hn
  rw [product_degree] at hh
  have hv := h.degree (i := 1) (by omega)
  omega

theorem centered_value (he : f = C c*((X-C z)^m*(X-C w)^m)) :
    (f.comp (X+C z)).coeff m = c*(z-w)^m := by
  have ht := coeff_X_pow_mul ((X+C z-C w)^m) m 0
  rw [zero_add] at ht
  rw [he,mul_comp,C_comp,mul_comp,pow_comp,sub_comp,X_comp,C_comp,add_sub_cancel_right,
    pow_comp,sub_comp,X_comp,C_comp,coeff_C_mul,ht,coeff_zero_eq_eval_zero,eval_pow,eval_sub,
    eval_add,eval_X,eval_C,eval_C,zero_add]

theorem Shared.front_both (h : Shared P m z l w r) :
    (border (frame z l P)).coeff m = (border P).coeff (2*m)*(z-w)^m ∧
    (border (frame w r P)).coeff m = (border P).coeff (2*m)*(w-z)^m := by
  rw [frame_border,frame_border]
  exact ⟨centered_value h.front,centered_value (h.front.trans (by rw [mul_comm ((X-C z)^m)]))⟩

theorem Shared.flat_both (h : Shared P (m+1) z l w r) (he : border P = 0) :
    ∃ c, entry (frame z l P) 2 m = c*(z-w)^m ∧ entry (frame w r P) 2 m = c*(w-z)^m := by
  have hh := h.flat he
  have hv := h.factor (k := m) hh (by omega) (by omega)
  rw [← coeffX_coeff,← coeffX_coeff,frame_row z l hh,frame_row w r hh]
  exact ⟨_,centered_value hv,centered_value (hv.trans (by rw [mul_comm ((X-C z)^m)]))⟩

theorem Shared.next_both (h : Shared P (m+1) z l w r) :
    ∃ c, entry (frame z l P) 2 m = c*(z-w)^m ∧ entry (frame w r P) 2 m = c*(w-z)^m := by
  let a := (border P).coeff (2*(m+1))
  let A := linear z l^(m+1)
  let B := linear w r^(m+1)
  let H := MvPolynomial.C a*(A*B)
  have h₀ : H = linear z l^(m+1)*(MvPolynomial.C a*B) := by unfold H A;ring
  have h₁ : H = linear w r^(m+1)*(MvPolynomial.C a*A) := by unfold H B;ring
  have hz := frame_pow z l (m+1) (MvPolynomial.C a*B)
  have hw := frame_pow w r (m+1) (MvPolynomial.C a*A)
  rw [← h₀] at hz
  rw [← h₁] at hw
  have hh : Shared (P-H) (m+1) z l w r := by
    have hf (u v : K) : frame u v (P-H) = frame u v P-frame u v H := by
      simp only [frame,center,map_sub]
    refine ⟨h.ne,h.bound.sub ?_,by rw [hf]; exact h.left.sub hz.1,by rw [hf];exact h.right.sub hw.1⟩
    exact ((((linear_bound z l).pow (m+1)).mul ((linear_bound w r).pow (m+1))).C_mul a).mono
      (by omega)
  have he : border (P-H) = 0 := by
    rw [map_sub,sub_eq_zero]
    exact h.front.trans (by simp only [H,A,B,linear,map_mul,map_pow,map_sub,border_y,border_C,
      border_x,mul_zero,sub_zero];rfl)
  have he' (u v : K) (h₀ : entry (frame u v H) 2 m = 0) :
      entry (frame u v (P-H)) 2 m = entry (frame u v P) 2 m := by
    rw [show frame u v (P-H) = frame u v P-frame u v H by simp only [frame,center,map_sub],
      entry,MvPolynomial.coeff_sub,← entry,← entry,h₀,sub_zero]
  have hn := hh.flat_both he
  rwa [he' z l (hz.2 2 m (by omega)),he' w r (hw.2 2 m (by omega))] at hn

end J2.TwinFour
