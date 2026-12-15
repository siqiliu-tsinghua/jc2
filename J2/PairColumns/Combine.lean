module

public import J2.PairColumns.Series
public import J2.MomentOrder.Infinity
public import J2.Residue.Horizontal
public import J2.Residue.TripleTests
public import J2.GD.Orders

/-! # Comparing several finite moment expansions with decay at infinity -/

@[expose] public section
noncomputable section
namespace J2.PairColumns
open Polynomial Poles Residue

variable {K : Type*} [Field K] {P Q U V H T R : Plane K} {z J : K} {f A : K[X]}
    {r s g M B u v D c k m e N i j : ℕ}

theorem translated {t : K} (h : Series (translateX t P) (translateX t Q) U V m u v e)
    (hr : Fraction P (y K^j*Q) m A R) (hn : 0 < N) :
    ∃ T W, Piece U (y K^j*V) T W m N ∧
      Expansion (expand K v ((slice R (m-1)).comp (X+C t)))
        (expand K v ((A*slice P m).comp (X+C t))) (slice W (m-1)) (e+u*j) N := by
  have hw := hr.translate t
  rw [map_mul,map_pow,show translateX t (y K) = y K from subst_y _ _] at hw
  obtain ⟨T,W,hT,ht⟩ := h hn hw
  rw [slice_translateX,slice_translateX,← mul_comp] at ht
  exact ⟨T,W,hT,ht⟩

theorem cost {t : K} (h : Series (translateX t P) (translateX t Q) U V m u v e)
    (hr : Fraction P (y K^j*Q) m A R) (hv : 0 < v)
    (hd : A*slice P m ≠ 0) (hn : slice R (m-1) ≠ 0) (hi : i < N)
    (h₀ : ∀ {T W}, Piece U (y K^j*V) T W m N → X^i ∣ slice W (m-1)) :
    v*(A*slice P m).rootMultiplicity t+i ≤ v*(slice R (m-1)).rootMultiplicity t+e+u*j := by
  obtain ⟨_,_,hp,hg⟩ := translated h hr (by omega : 0 < N)
  have hd' := mt (comp_X_add_C_eq_zero_iff (t := t)).mp hd
  have hn' := mt (comp_X_add_C_eq_zero_iff (t := t)).mp hn
  have hu := pole hg ((expand_ne_zero hv).mpr hd') ((expand_ne_zero hv).mpr hn') hi.le (h₀ hp)
  rw [order_ramify hv hd',order_ramify hv hn',order_comp hd (by simp),
    order_comp hn (by simp),eval_add,eval_X,eval_C,zero_add,← add_assoc] at hu
  exact hu

theorem tests {t : K} (h : Series (translateX t P) (translateX t Q) U V m u v e)
    (hr : NullResidue P (y K^j*Q) m) (hv : 0 < v)
    (hd : slice P m ≠ 0) (hi : i < N) : Test U V m N i j := by
  obtain ⟨A,R,hA,hr,he⟩ := hr
  obtain ⟨_,W,hp,hg⟩ := translated h hr (by omega : 0 < N)
  rw [he,zero_comp,map_zero] at hg
  have hc := zero hg ((expand_ne_zero hv).mpr (mt comp_X_add_C_eq_zero_iff.mp
    (mul_ne_zero hA hd)))
  exact Test.plain ⟨_,W,hp,by rw [← slice_coeff]; exact X_pow_dvd_iff.mp hc i hi⟩

variable [CharZero K] [IsAlgClosed K] {a b n p : ℕ}

theorem vanish (h : Horizontal P Q T r s a b) (hz : Below P Q (r*b) j)
    (hk : 0 < k) (hb : k*b ≤ a) (hl : p*a < n*((j+1)*k))
    (hc : ∀ t : K, 0 < (row T).rootMultiplicity t →
      ∀ {A R}, Fraction P (y K^j*Q) (r*b) A R → A*slice P (r*b) ≠ 0 →
        slice R (r*b-1) ≠ 0 →
        n*(A*slice P (r*b)).rootMultiplicity t ≤
          n*(slice R (r*b-1)).rootMultiplicity t+p*(row T).rootMultiplicity t) :
    NullResidue P (y K^j*Q) (r*b) := by
  obtain ⟨hp,hd,ho⟩ := h.top_orders
  have hm := Nat.mul_pos h.data.left_pos h.pos
  have hh := (h.minimal.horizontal h.left).bound
  obtain ⟨_,hq⟩ := bound_exists (y K^j*Q) (axis 1)
  obtain ⟨l,R,g⟩ := fraction hh hm hq
  have hA := pow_ne_zero l hp
  have ht := mul_ne_zero hA hp
  refine ⟨_,_,hA,g,?_⟩
  by_contra hn
  have hi := MomentOrder.infinity g hz hh hm hA hp hn h.minimal.keller (b := 1) (by
    intro i hi
    have hu := degree_mem hi
    rw [degree_pair,h.data.left,mul_add] at hu
    rw [hd,wt_dir,Nat.cast_one,mul_one,mul_one,mul_one]
    omega) hk (by rw [hd,mul_left_comm]; exact Nat.mul_le_mul_left _ hb)
  have hx : (slice P (r*b)^l*slice P (r*b))^n ∣ slice R (r*b-1)^n*row T^p := by
    apply GD.dvd_of_orders (pow_ne_zero n ht)
    intro t
    rw [rootMultiplicity_mul (mul_ne_zero (pow_ne_zero n hn) (pow_ne_zero p h.ne)),
      order_pow ht,order_pow hn,order_pow h.ne]
    rcases Nat.eq_zero_or_pos ((row T).rootMultiplicity t) with he|he
    · rw [rootMultiplicity_mul ht,order_pow hp,ho,he]
      simp
    exact hc t he g ht hn
  have hv := natDegree_le_of_dvd hx (mul_ne_zero (pow_ne_zero n hn) (pow_ne_zero p h.ne))
  rw [natDegree_mul (pow_ne_zero n hn) (pow_ne_zero p h.ne),natDegree_pow,natDegree_pow,
    natDegree_pow,h.degree] at hv
  have hu := Nat.mul_le_mul_left n hi
  rw [mul_add] at hu
  omega

end J2.PairColumns
