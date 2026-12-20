module

public import J2.ThreeNinetyOne.Eleven.Critical
public import J2.GD.Jet.Truncate
public import J2.GD.Jet.Agree
public import J2.GD.Jet.Theta

/-! # A fourth root describing the first four terms to order twelve -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial Residue GD

variable {K : Type*} [Field K] [CharZero K]
    {P Q R A B : Plane K} {J β δ z u v : K} {i j n m : ℕ}
    {f g a b p q t s : K[X]} {h d l r w : K[X]}

omit [CharZero K] in
theorem drift_congr (he : Agree n f g) (i j : ℕ) (u v : K) :
    Agree n (drift i j u v f) (drift i j u v g) :=
  ((Agree.refl _).mul he.radial).add ((Agree.refl _).mul he)

omit [CharZero K] in
theorem drift_power (h : K[X]) (u v : K) :
    drift 24 4 u v (h^4) = 4*h^3*drift 6 1 u v h := by
  norm_num [drift,GD.radial,derivative_pow,map_ofNat]
  ring

theorem fourth_root (k : ℕ) (hk : 0 < k) (hf : f.eval 0 = β^4) (hn : β ≠ 0) :
    ∃ h : K[X], h.eval 0 = β ∧ Agree k f (h^4) := by
  have hu : (C (β^4)⁻¹*f).eval 0 = 1 := by simp [hf,hn]
  obtain ⟨r,hr,_⟩ := jet_truncate (q:=k) 1 (by decide : 0 < 4) hk hu
  refine ⟨C β*r,by simp [hr.value],?_⟩
  have ha := (Agree.refl (C (β^4))).mul hr.congr.symm
  rw [pow_one,← mul_assoc,← map_mul,mul_inv_cancel₀ (pow_ne_zero 4 hn),map_one,one_mul] at ha
  rwa [mul_pow,← map_pow]

theorem System.power (e : System f g a b p q t s β z J)
    (hf : Agree 12 f (h^4)) (ha : Agree 12 a (4*h^3*d)) :
    Agree 12 p (6*h^2*d^2) ∧ Agree 12 t (4*h*d^3) := by
  have he : Agree 12 (8*f*p) (3*a^2) := e.even
  have ho : Agree 12 (8*f^2*t) (4*f*a*p-a^3) := by
    have ht : Agree 18 (8*f^2*t-4*f*a*p+a^3) 0 := by
      unfold Agree
      rw [sub_zero]; exact e.odd
    unfold Agree
    rw [show 8*f^2*t-(4*f*a*p-a^3) = 8*f^2*t-4*f*a*p+a^3-0 by ring]
    exact ht.lower (by decide)
  have hp : Agree 12 p (6*h^2*d^2) := by
    apply (xpow_cancel (f:=8*f) (g:=p-6*h^2*d^2) (q:=12)
      (by norm_num [e.fe,e.nz])).mp
    rw [mul_sub]
    apply he.trans
    refine ((Agree.refl _).mul (ha.pow 2)).trans ?_
    apply Agree.symm
    convert ((Agree.refl 8).mul hf).mul (Agree.refl (6*h^2*d^2)) using 1
    ring
  refine ⟨hp,?_⟩
  apply (xpow_cancel (f:=8*f^2) (g:=t-4*h*d^3) (q:=12)
    (by norm_num [e.fe,e.nz])).mp
  rw [mul_sub]
  apply ho.trans
  refine (((((Agree.refl _).mul hf).mul ha).mul hp).sub (ha.pow 3)).trans ?_
  apply Agree.symm
  convert ((Agree.refl 8).mul (hf.pow 2)).mul (Agree.refl (4*h*d^3)) using 1
  ring

end J2.ThreeNinetyOne.Eleven
