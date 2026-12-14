module

public import J2.Local.Sector
public import J2.Residue.PowerEquality

/-! # Upper bounds at a translated point of an outer face

The external exponent changes twice, first by reindexing at (s,τ) and
then by taking an inward face after the translation. Keep the first
degree as well so that the estimate is stable under products and padding.
-/

@[expose] public section
noncomputable section
namespace J2
open MvPolynomial

variable {K : Type*} [Field K] {P Q : Plane K} {w : Weight}
  {E F A B D L r t c : ℤ} {n : ℕ} {z : K} {f g j : Polynomial K}

theorem Bound.reindex_raise (h : Bound w P r) (hle : r ≤ t) (i : Fin 2) :
    reindex w t i P = x K^(t-r).toNat * reindex w r i P := by
  rw [P.as_sum,map_sum,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have := h d hd
  rw [reindex_term,reindex_term,show (t-wt w d).toNat = (t-r).toNat+(r-wt w d).toNat by omega,
    pow_add]
  ring

structure Arc (K : Type*) [Field K] (τ : ℤ := 1) where
  s : ℤ
  a : ℤ
  b : ℤ
  V : Plane K
  z : K
  sp : 0 < s
  ap : 0 < a
  bp : 0 < b
  initial : border V = Polynomial.X + Polynomial.C z
  derivative : pderiv 1 V = 1

namespace Arc
variable {τ : ℤ} (v : Arc K τ)

def outer : Weight := dir v.s τ
def inner : Weight := inward v.a v.b
def chart (r : ℤ) (P : Plane K) := subst (x K) v.V (reindex v.outer r 1 P)

@[simp] theorem left : v.outer 0 = v.s := rfl
@[simp] theorem right : v.outer 1 = τ := rfl

theorem starts (h : Top v.outer P r) :
    Starts (v.chart r P) ((faceCol v.outer r P).rootMultiplicity v.z) := by
  have hn := h.faceCol_ne (show v.outer 0 ≠ 0 from v.sp.ne')
  have he : border (v.chart r P) = (faceCol v.outer r P).comp
      (Polynomial.X+Polynomial.C v.z) := by
    rw [chart,border_subst,h.bound.border_reindex,v.initial]; rfl
  constructor
  · rw [he,Ne,Polynomial.comp_X_add_C_eq_zero_iff]; exact hn
  · rw [he,Polynomial.rootMultiplicity_eq_natTrailingDegree]

theorem chart_mul (hp : Bound v.outer P r) (hq : Bound v.outer Q t) :
    v.chart (r+t) (P*Q) = v.chart r P*v.chart t Q := by
  rw [chart,hp.reindex_mul hq,map_mul]; rfl

theorem chart_pow (hp : Bound v.outer P r) (n : ℕ) :
    v.chart (n*r) (P^n) = v.chart r P^n := by
  rw [chart,hp.reindex_pow,map_pow]; rfl

theorem chart_x (n : ℕ) : v.chart (n*v.s) ((x K)^n) = 1 := by
  have h := reindex_term v.outer (n*v.s) 1 (idx n 0) (1:K)
  simp only [monomial_pair,idx_left,idx_right,wt_pair,v.left,Nat.cast_zero,zero_mul,
    add_zero,sub_self,Int.toNat_zero,pow_zero,map_one,mul_one,one_mul] at h
  rw [chart,h,map_one]

structure Estimate (E A : ℤ) (Q : Plane K) (F B : ℤ) : Prop where
  bound : ∃ t D : ℤ, Top v.outer Q t ∧ Bound v.inner (v.chart t Q) D ∧
    E*(D+v.b*(t-v.s*F)) ≤ B*A

namespace Estimate
variable {v : Arc K τ} {F' B' : ℤ}

theorem mul (h : v.Estimate E A P F B) (k : v.Estimate E A Q F' B') :
    v.Estimate E A (P*Q) (F+F') (B+B') := by
  obtain ⟨r,d,hp,hp',he⟩ := h.bound
  obtain ⟨t,u,hq,hq',hf⟩ := k.bound
  exact ⟨_,_,hp.mul hq,by rw [v.chart_mul hp.bound hq.bound]; exact hp'.mul hq',
    by linear_combination he+hf⟩

theorem pow (h : v.Estimate E A P F B) (n : ℕ) :
    v.Estimate E A (P^n) (n*F) (n*B) := by
  obtain ⟨r,d,hp,hp',he⟩ := h.bound
  exact ⟨_,_,hp.pow n,by rw [v.chart_pow hp.bound]; exact hp'.pow n,
    by linear_combination (n:ℤ)*he⟩

theorem scale (h : v.Estimate E A P F B) {d : K} (hd : d ≠ 0) :
    v.Estimate E A (C d*P) F B := by
  obtain ⟨r,u,hp,hp',he⟩ := h.bound
  refine ⟨r,u,hp.C_mul hd,?_,he⟩
  rw [chart,reindex_C_mul,map_mul,subst_C]
  exact hp'.C_mul _

theorem unit (n : ℕ) (v : Arc K τ) : v.Estimate E A ((x K)^n) n 0 := by
  have ht : Top v.outer (x K) v.s :=
    top_of_homogeneous (isWeightedHomogeneous_X K _ 0) (X_ne_zero _)
  refine ⟨n*v.s,0,ht.pow n,?_,by ring_nf; exact le_rfl⟩
  rw [v.chart_x]
  simpa using bound_C v.inner (1:K)

theorem pad (h : v.Estimate E A P F B) (hf : F ≤ F') :
    v.Estimate E A (x K^(F'-F).toNat*P) F' B := by
  have hh := (unit (F'-F).toNat v).mul h
  rwa [Int.toNat_of_nonneg (sub_nonneg.mpr hf),sub_add_cancel,zero_add] at hh

end Estimate
end Arc
end J2
