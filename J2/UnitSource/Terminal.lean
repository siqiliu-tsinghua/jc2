module

public import J2.UnitSource.Basic
public import J2.Residue.Terminal

/-! # Critical denominators at a simple centre with nonconstant source -/

@[expose] public section
noncomputable section
namespace J2.UnitSource
open Polynomial Residue Cluster

variable {K : Type*} [Field K] {P Q U V W H : Plane K} {a b k m l n r s d e D N c : ℕ}
    {z J : K} {E F R S : ℤ}

theorem vanishing (h : Bound (inward a b) P (-((a:ℤ)*m))) (hd : ¬ b ∣ a*m) :
    (border (focus a b m P)).eval 0 = 0 := by
  rw [← coeff_zero_eq_eval_zero,border_coeff]
  by_contra hn
  obtain ⟨u,hu,he⟩ := reindex_hit (w := inward a b) (R := -((a:ℤ)*m))
    (P := P) (i := 1) (MvPolynomial.mem_support_iff.mpr hn)
  rw [idx_eq_iff] at he
  have ht := h u hu
  have hx := he.1
  rw [wt_inward,← he.2,Nat.cast_zero,mul_zero,add_zero,← Nat.cast_mul,← Nat.cast_mul] at ht hx
  exact hd ⟨u 0,by omega⟩

variable [CharZero K]

/-- If the critical denominator misses both heights, the constant
coefficient of the transformed bracket cannot be a unit. -/
theorem terminal (h : UnitSource E F n P Q) (ha : 0 < a) (hb : 0 < b)
    (he : a*r + a*s = a + b*n) (hr : ¬ b ∣ a*r) (hs : ¬ b ∣ a*s) :
    ¬ Reached P Q r s a b := by
  rintro ⟨hp,hq⟩
  obtain ⟨J,W,hJ,hj,hw⟩ := h.reindex ha hb hp hq (l := 0) (by
    rw [← Nat.cast_mul,← Nat.cast_mul,← Nat.cast_mul]
    omega)
  have ht := congrArg border hj
  rw [border_localJac,pow_zero,one_mul,hw] at ht
  have hu := congrArg (eval (0:K)) ht
  have hp₀ := vanishing hp hr
  have hq₀ := vanishing hq hs
  unfold focus at hp₀ hq₀
  simp only [eval_sub,eval_mul,hp₀,hq₀,mul_zero,zero_mul,sub_zero,eval_C] at hu
  exact hJ hu.symm

theorem simple [IsAlgClosed K] (h : UnitSource (↑(2*D:ℕ)) (↑(3*D:ℕ)) n P Q)
    (hp : Starts P 2) (hq : Starts Q 3) (hn : 0 < n) (hd : n ≤ 4*D)
    (h₂ : ¬4 ∣ n*2) (h₃ : ¬4 ∣ n*3) : False := by
  have hh : Perturbed P Q 2 3 D n := ⟨by decide,by decide,by decide,hp,hq,h.divides⟩
  obtain ⟨U,V,path,_,ht⟩ := hh.reach hn (by decide : 0 < 4) hd (by omega)
  exact (h.shifts path).terminal hn (by decide : 0 < 4) (by omega) h₂ h₃ ht

end J2.UnitSource
