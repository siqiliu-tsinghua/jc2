module

public import J2.Coefficients.Horizontal
public import J2.Poles.Reverse

/-! # Evaluation of a chart in the rational function field of the original plane -/

@[expose] public section
noncomputable section
namespace J2.TwoRoots
open MvPolynomial

variable {K L : Type*} [Field K] [Field L]
  {w : Weight} {d : ℤ} {P Q : Plane K}

def atPair (f : K →+* L) (a b : L) : Plane K →+* L :=
  eval₂Hom f (fun i : Fin 2 => if i = 0 then a else b)

@[simp] theorem at_x (f : K →+* L) (a b : L) : atPair f a b (x K) = a := by
  simp [atPair,x]

@[simp] theorem at_y (f : K →+* L) (a b : L) : atPair f a b (y K) = b := by
  simp [atPair,y]

@[simp] theorem at_C (f : K →+* L) (a b : L) (c : K) :
    atPair f a b (C c) = f c := eval₂Hom_C _ _ _

theorem at_self (f : Plane K →+* L) : atPair (f.comp C) (f (x K)) (f (y K)) = f := by
  apply MvPolynomial.ringHom_ext
  · intro c; rw [at_C]; rfl
  · intro i; fin_cases i
    · exact at_x _ _ _
    · exact at_y _ _ _

theorem map_subst (f : Plane K →+* L) (U V P : Plane K) :
    f (subst U V P) = atPair (f.comp C) (f U) (f V) P := by
  change (f.comp (subst U V).toRingHom) P = _
  suffices f.comp (subst U V).toRingHom = atPair (f.comp C) (f U) (f V) by rw [this]
  apply MvPolynomial.ringHom_ext
  · intro c; simp
  · intro i; fin_cases i
    · simp [← show x K = X 0 from rfl]
    · simp [← show y K = X 1 from rfl]

theorem at_subst (f : K →+* L) (a b : L) (U V P : Plane K) :
    atPair f a b (subst U V P) = atPair f (atPair f a b U) (atPair f a b V) P := by
  rw [map_subst,show (atPair f a b).comp C = f from RingHom.ext (at_C f a b)]

theorem at_reindex (h : Bound w P d) (f : K →+* L) {a : L} (ha : a ≠ 0) (b : L) :
    atPair f a b (reindex w d 1 P) =
      a^d * atPair f (a^(-w 0)) (a^(-w 1)*b) P := by
  rw [P.as_sum,map_sum,map_sum,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have he : a^(d-wt w m).toNat = a^d*((a^(-w 0))^(m 0)*(a^(-w 1))^(m 1)) := by
    rw [← zpow_natCast,Int.toNat_of_nonneg (sub_nonneg.mpr (h m hm)),
      ← zpow_natCast _ (m 0),← zpow_natCast _ (m 1),← zpow_mul,← zpow_mul,
      ← zpow_add₀ ha,← zpow_add₀ ha]
    congr 1
    rw [wt_pair]
    ring
  rw [reindex_term,monomial_pair,map_mul,map_mul,map_pow,map_pow,at_C,at_x,at_y,
    map_mul,map_mul,map_pow,map_pow,at_C,at_x,at_y,mul_pow,he]
  ring

abbrev RatPlane (K : Type*) [Field K] := FractionRing (Plane K)

abbrev embed (K : Type*) [Field K] := algebraMap (Plane K) (RatPlane K)
abbrev base (K : Type*) [Field K] := (embed K).comp C

theorem inj (K : Type*) [Field K] : Function.Injective (embed K) :=
  IsFractionRing.injective _ _

theorem sx_ne (K : Type*) [Field K] : embed K (x K) ≠ 0 :=
  (map_ne_zero_iff _ (inj K)).mpr (X_ne_zero _)

end J2.TwoRoots
