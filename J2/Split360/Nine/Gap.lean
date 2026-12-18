module

public import J2.Split360.Nine.Approx

/-! # Translation invariance of the first negative coefficient -/

@[expose] public section
noncomputable section
namespace J2.Split360.Nine
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] {P Q R H U V T B W G F : Plane K} {z u v a b t w c e J : K}
    {f g p q r s d L M A D : K[X]} {m n i j k l N : ℕ}

theorem pad_product (h : x K^n ∣ P) (Q : Plane K) :
    coeffX (Q*P) n=border Q*coeffX P n := by
  obtain ⟨V,hv⟩ := h
  rw [hv,mul_left_comm]
  change coeffX (x K^n*(Q*V)) (n+0)=border Q*coeffX (x K^n*V) (n+0)
  rw [coeffX_pad,coeffX_pad,coeffX_zero,coeffX_zero,map_mul]

theorem pad_power (h : x K^n ∣ P-Q) (hp : border P=1) (hq : border Q=1) (m : ℕ) :
    coeffX (P^m-Q^m) n=m*(coeffX P n-coeffX Q n) := by
  rw [← geom_sum₂_mul,pad_product h,coeffX_sub,map_sum]
  simp [hp,hq]

theorem Approx.root_pad [CharZero K] (h : Approx m n k P R) :
    x K^(k+1) ∣ root m (topY n P) 18-topY k R := by
  have hr := (h.target.pow m).bound
  rw [h.size] at hr
  have hw : x K^(k+1) ∣ topY n P-topY n (R^m) := by
    apply pad_iff.mpr
    intro i hi
    have := h.range
    have hh := h.rem.slice_zero (j:=n-i) (by omega)
    rw [slice_sub,sub_eq_zero] at hh
    rw [topRow h.source.bound (by omega : i+(n-i)=n),topRow hr (by omega : i+(n-i)=n),hh]
  apply root_unique h.positive (root_border (top_border h.source) ..) (top_border h.target)
  rw [← top_pow h.target.bound,h.size]
  have hh := (pow_dvd_pow (x K) h.short.le).trans (root_pow h.positive (top_border h.source) 18)
  convert dvd_sub hw hh using 1
  ring

theorem Approx.gap [CharZero K] (h : Approx m n k P R) :
    slice (P-R^m) (n-(k+1))=m*term m n P (k+1) := by
  have hr := (h.target.pow m).bound
  rw [h.size] at hr
  have hp := pad_power h.root_pad (root_border (top_border h.source) ..) (top_border h.target) m
  have hx := coeffX_eq (root_pow h.positive (top_border h.source) 18) h.short
  have ht : k+1+(n-(k+1))=n := Nat.add_sub_of_le h.range
  rw [coeffX_sub,← hx,← top_pow h.target.bound,h.size,topRow h.source.bound ht,topRow hr ht,
    top_high _ (by omega : k < k+1),sub_zero,← slice_sub] at hp
  exact hp

theorem translate_seventh [CharZero K] (hp : MonicY P 36) (f : K[X]) :
    term 6 36 (translateY f P) 7=term 6 36 P 7 := by
  obtain ⟨R,h,_⟩ := approximate hp (m:=6) (d:=6) (by decide) rfl (by decide) (by decide)
  have ht := (h.move f).gap
  rw [← map_pow,← map_sub,h.rem.translateY_top,h.gap] at ht
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (by decide : (6:ℕ)≠0)) ht.symm

end J2.Split360.Nine
