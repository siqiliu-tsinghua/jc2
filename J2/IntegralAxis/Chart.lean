module

public import J2.IntegralAxis.Lower
public import J2.Residue.Regular
public import J2.Local.DeflateX

/-! # Descending the diagonal reflection to a polynomial chart -/

@[expose] public section
noncomputable section
namespace J2.IntegralAxis
open MvPolynomial Residue

variable {K : Type*} [Field K] {P Q F G : Plane K} {e k p m E D n : ℕ} {J : K}

theorem Arc.short (h : Arc m (e*m) P) (hm : 2 ≤ m) :
    Bound (inward 2 1) P (-(2*e:ℤ)) := by
  obtain ⟨T,hT⟩ := h
  have hl : Bound (inward 2 1) (subst (x K) (y K+x K^2*along T) P) (-(2*e:ℤ)) := by
    intro d hd
    have h' := hT _ hd
    rw [wt_inward,Nat.cast_mul,one_mul] at h'
    rw [wt_inward]
    have hm' : (2:ℤ) ≤ m := by omega
    nlinarith [mul_nonneg (sub_nonneg.mpr hm') (Int.natCast_nonneg (d 0)),
      Int.natCast_nonneg (d 0), Int.natCast_nonneg (d 1)]
  have hu : Bound (inward 2 1) (x K^2*along T) (inward 2 1 1) :=
    (((bound_x K _).pow 2).mul (nonpos _ 2 1)).mono (by decide)
  have he := hl.subst (bound_x K _) ((bound_y K _).sub hu)
  simp only [subst_subst,map_add,map_mul,map_pow,subst_y,subst_x,subst_along,
    sub_add_cancel,subst_id] at he
  exact he

def chart (p E : ℕ) (P : Plane K) := deflateX p (reindex (dir 1 1) E 1 P)

theorem stretch (h : Grid P (p-1) p E) (hp : 0 < p) :
    inflateX p (chart p E P) = reindex (dir 1 1) E 1 P := by
  apply inflateX_deflateX
  intro d hd
  obtain ⟨v,hv,rfl⟩ := reindex_hit hd
  rw [idx_left]
  have hg := h _ hv
  have ht : (p:ℤ) ∣ E-wt (dir 1 1) v := by
    rw [wt_dir]
    rw [Nat.cast_sub hp,Nat.cast_one] at hg
    convert dvd_sub (dvd_neg.mpr hg) (dvd_mul_right (p:ℤ) (v 1:ℤ)) using 1
    ring
  by_cases hl : 0 ≤ (E:ℤ)-wt (dir 1 1) v
  · exact_mod_cast (show (p:ℤ) ∣ ((E:ℤ)-wt (dir 1 1) v).toNat by
      rw [Int.toNat_of_nonneg hl]; exact ht)
  rw [Int.toNat_of_nonpos (by omega)]
  exact dvd_zero _

theorem chart_source [CharZero K] (hp : 0 < p)
    (ha : Bound (dir 1 1) P E) (hb : Bound (dir 1 1) Q D)
    (hu : Grid P (p-1) p E) (hv : Grid Q (p-1) p D)
    (hj : localJac E D P Q = C J*x K^n)
    (he : E+D = n+2+(p*k+(p-1))) :
    jac (chart p E P) (chart p D Q) = C (J/p)*x K^k := by
  have hw : dir 1 1 = inward (-1) (-1) := by simp [inward]
  rw [hw] at ha hb
  have hs := inward_source ha hb hj
  rw [← hw,neg_one_mul,neg_one_mul,neg_one_mul,neg_add_cancel,neg_add_cancel,
    Int.cast_neg,Int.cast_one,neg_one_mul,map_neg,show
      ((E:ℤ)+D+ -1+ -(n:ℤ)).toNat = p*k+(p-1)+1 by omega,
    pow_succ,← stretch hu hp,← stretch hv hp] at hs
  apply jac_inflateX hp
  apply mul_left_cancel₀ (show x K ≠ 0 from X_ne_zero _)
  simp only [localJac,radial,Int.cast_zero,zero_mul] at hs
  unfold jac
  linear_combination -hs

structure Rim (P : Plane K) (n e : ℕ) : Prop where
  bound : Bound (axis 0) P n
  high : entry P n e ≠ 0
  only : ∀ j, entry P n j ≠ 0 → j = e

theorem chart_rim {f : Polynomial K} (h : Side m p (e*m) P) (hm : 2 ≤ m)
    (ha : Bound (dir 1 1) P (↑(e*m:ℕ))) (hp : 0 < p)
    (he : e*m = p*n+e) (hf : border P = f^e) (hn : f ≠ 0)
    (ho : f.rootMultiplicity 0 = 1) : Rim (chart p (e*m) P) n e := by
  have hs := h.arc.short hm
  have hit {d : Exponent} (hd : d ∈ (chart p (e*m) P).support) :
      d 0 ≤ n ∧ (d 0 = n → d 1 = e) := by
    have hu := inflateX_mem hp hd
    rw [stretch h.grid hp] at hu
    obtain ⟨v,hv,he'⟩ := reindex_hit hu
    obtain ⟨h₁,h₂⟩ := idx_eq_iff.mp he'
    have hb := ha _ hv
    have hh := hs _ hv
    rw [wt_dir] at hb h₁
    rw [wt_inward] at hh
    have : p*d 0 ≤ p*n := by omega
    exact ⟨Nat.le_of_mul_le_mul_left this hp,by intro hd'; rw [hd'] at h₁; omega⟩
  refine ⟨fun d hd => by rw [wt_axis]; exact_mod_cast (hit hd).1,?_,
    fun j hj => by simpa using (hit (mem_support_iff.mpr hj)).2 (idx_left _ _)⟩
  rw [← entry_inflateX hp,stretch h.grid hp,ha.reindex_entry (i := 0) (by omega),
    entry,← border_coeff,hf]
  have hh : (f^e).rootMultiplicity 0 = e := by rw [order_pow hn,ho,mul_one]
  have ht := Polynomial.coeff_natTrailingDegree_ne_zero.mpr (pow_ne_zero e hn)
  rw [← row_order_zero,hh] at ht
  exact ht

end J2.IntegralAxis
