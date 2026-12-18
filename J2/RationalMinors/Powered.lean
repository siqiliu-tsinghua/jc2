module

public import J2.Residue.PowerEquality
public import J2.MomentOrder.Lower
public import J2.RationalMinors.Jet

/-! # Directional source of a quotient of powers of a Keller pair -/

@[expose] public section
noncomputable section
namespace J2.RationalMinors
open Polynomial Residue Minors
open scoped Classical

variable {K : Type*} [Field K] {P Q : Plane K} {a b : ℤ} {m k E : ℕ}

def Powered (P Q : Plane K) : Prop :=
  ∃ (U V : Plane K) (p q : ℕ), Keller U V ∧ 0 < p ∧ P = U^p ∧ Q = V^q

theorem linear (hj : Keller P Q) : Powered P Q :=
  ⟨P,Q,1,1,hj,by decide,(pow_one _).symm,(pow_one _).symm⟩

theorem Powered.translate (h : Powered P Q) (z : K) :
    Powered (translateX z P) (translateX z Q) := by
  obtain ⟨U,V,p,q,hj,hp,rfl,rfl⟩ := h
  exact ⟨_,_,p,q,(translateX_keller z).comp hj,hp,map_pow _ _ _,map_pow _ _ _⟩

theorem Powered.chart (hj : Powered P Q) (hp : Bound (dir a b) P E)
    (he : (k:ℤ)*a+m*b = E) (hk : (slice P m).coeff k ≠ 0) :
    ∃ F : ℕ, Bound (dir a b) Q F ∧
      Moment.Ratio (reindex (dir a b) E 1 P) (reindex (dir a b) F 1 Q) E F (b+a) := by
  obtain ⟨U,V,p,q,hj,hp',rfl,rfl⟩ := hj
  have hn : U ≠ 0 := by
    intro hu
    have ht := hj.pos_left
    simp [hu] at ht
  obtain ⟨t,ht⟩ := top_exists (dir a b) hn
  have hE : (p:ℤ)*t = E := by
    apply ((ht.pow p).le hp).antisymm
    rw [slice_coeff] at hk
    have hh := (ht.pow p).bound (idx k m) (MvPolynomial.mem_support_iff.mpr hk)
    rwa [wt_dir,idx_left,idx_right,he] at hh
  have hpos : 0 ≤ t :=
    nonneg_of_mul_nonneg_right (by rw [hE]; omega : 0 ≤ (p:ℤ)*t) (by omega)
  let D := t.toNat
  have hu : Bound (dir a b) U D := ht.bound.mono (by unfold D; omega)
  have heq : E = p*D := by
    unfold D
    exact_mod_cast (by rw [Nat.cast_mul,Int.toNat_of_nonneg hpos,hE] : (E:ℤ) = ↑(p*t.toNat:ℕ))
  obtain ⟨w,hw⟩ := bound_exists V (dir a b)
  let d := w.toNat
  have hv : Bound (dir a b) V d := hw.mono (by unfold d; omega)
  have hs : Source (reindex (dir a b) D 1 U) (reindex (dir a b) d 1 V) D d (b+a) := by
    simpa using (jac_source hj).dir_change (by decide) hu hv (by simp) (by simp)
  have ho : Moment.Order (reindex (dir a b) D 1 U) (reindex (dir a b) d 1 V) D d (b+a) := by
    obtain ⟨J,hJ⟩ := hs
    rw [Moment.Order,hJ]
    exact dvd_mul_left _ _
  refine ⟨d*q,?_,?_⟩
  · rw [Nat.cast_mul,mul_comm]
    exact hv.pow q
  rw [heq,Nat.cast_mul,Nat.cast_mul,mul_comm (d:ℤ),hu.reindex_pow,hv.reindex_pow]
  exact (ho.power q).denominator hp'

end J2.RationalMinors
