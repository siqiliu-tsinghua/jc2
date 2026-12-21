module

public import J2.ThreeNinetyOne.Eleven.CubicRows

/-! # Projective scale for the two surviving directions -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good
local notation "L" => Good.linear

open IsLocalRing DoubleMinus
namespace DoublePlus

variable {K : Type*} [Field K] {O : ValuationSubring K}
  {f g h r s w : K[X]} {b c d e p q t : K} {n i j k m : ℕ}
  {F G H R S W : Polynomial (ResidueField O)} {a y z E P Q : ResidueField O}


/-- The pair of residues is projective. The integer w records the reduction of p³/q². -/
structure Scale (O : ValuationSubring K) (d p q : K) (B D : ResidueField O) (w : ℤ) : Prop where
  nz : d ≠ 0
  ne : q ≠ 0
  left : Red O p 0
  right : Red O q 0
  small : Red O d⁻¹ 0
  first : Red O (d*p) B
  second : Red O (d*q) D
  active : B ≠ 0 ∨ D ≠ 0
  ratio : Red O (p^3*q⁻¹^2) (w:ResidueField O)
  choices : w = 0 ∨ w = 2 ∧ D = 0
  clear : ∀ k l : ℕ, k+l ≤ 6 → Red O (d^k*q⁻¹^l*7) 0

theorem Basis.clear (x : Basis O t p q E P Q) (hQ : Q ≠ 0) (hq : q ≠ 0)
    (hd : Red O (d*q) a) (k l : ℕ) (hk : k+l ≤ 6) :
    Red O (d^k*q⁻¹^l*7) 0 := by
  have hv := ((x.seven.mul (x.small.pow (21-3*(k+l)))).mul
    ((x.right.inv hQ).pow (k+l))).mul (hd.pow k)
  have ht := x.nz
  rw [zero_pow (by omega : 21-3*(k+l) ≠ 0),mul_zero,zero_mul,zero_mul,
    inv_pow,mul_inv_rev,inv_pow,inv_inv,mul_pow,← pow_mul] at hv
  have hu : t^(21-3*(k+l))*t^(3*(k+l)) = t^21 := by
    rw [← pow_add,Nat.sub_add_cancel (by omega)]
  rw [mul_comm (q⁻¹^(k+l)),← mul_assoc, mul_assoc _ (t^(21-3*(k+l))) (t^(3*(k+l))),hu,
    pow_add,mul_pow,inv_pow,inv_pow] at hv
  convert hv using 1
  rw [inv_pow]
  field_simp

theorem Basis.scale [IsAlgClosed K] [CharP (ResidueField O) 7]
    (x : Basis O t p q E P Q) (hp : Red O p 0) (hq : Red O q 0)
    (hQ : Q ≠ 0) (ha : P = 0 ∨ Q^2 = 4*P^3) :
    ∃ d B D w, Scale O d p q B D w := by
  have hn : q ≠ 0 := fun he => hQ (x.right.of_eq_zero (by rw [he,mul_zero]))
  let u : Fin 2 → K := ![p,q]
  obtain ⟨d,hd,hm,i,hi⟩ := weighted O u (fun _ => 1) (fun _ => Nat.one_pos) ⟨1,hn⟩
  simp only [pow_one] at hm hi
  let v (j : Fin 2) : O := ⟨u j*d,hm j⟩
  have hv (j : Fin 2) : Red O (d*u j) (residue O (v j)) := ⟨_,mul_comm _ _,rfl⟩
  have hi' : residue O (v i) ≠ 0 := by
    rw [show v i = 1 from Subtype.ext hi,map_one]
    exact one_ne_zero
  let B := residue O (v 0)
  let D := residue O (v 1)
  have hb : Red O (d*p) B := hv 0
  have hc : Red O (d*q) D := hv 1
  have hu : B ≠ 0 ∨ D ≠ 0 := by
    fin_cases i
    · exact .inl hi'
    exact .inr hi'
  have hs : Red O d⁻¹ 0 := by
    have hz : Red O (u i) 0 := by
      fin_cases i
      · exact hp
      exact hq
    rwa [eq_inv_of_mul_eq_one_left hi] at hz
  have hr : Red O (p^3*q⁻¹^2) (P^3*Q⁻¹^2) := by
    have ht := x.nz
    convert (x.left.pow 3).mul ((x.right.inv hQ).pow 2) using 1
    field_simp
  rcases ha with he|he
  · rw [he,zero_pow (by decide : 3 ≠ 0),zero_mul] at hr
    exact ⟨d,B,D,0,hd,hn,hp,hq,hs,hb,hc,hu,by simpa using hr,.inl rfl,x.clear hQ hn hc⟩
  have h₇ : (7:ResidueField O) = 0 := by exact_mod_cast CharP.cast_eq_zero _ 7
  have hr' : P^3*Q⁻¹^2 = 2 := by
    rw [inv_pow,← div_eq_mul_inv,div_eq_iff (pow_ne_zero 2 hQ),he]
    linear_combination -P^3*h₇
  rw [hr'] at hr
  have hz := (hr.mul (hc.pow 2)).eq ((hb.pow 2).mul hp) (by field_simp)
  have h₂ : (2:ResidueField O) ≠ 0 := by
    intro h
    have ho : (1:ResidueField O) = 0 := by linear_combination h₇-3*h
    exact one_ne_zero ho
  rw [mul_zero,mul_eq_zero_iff_left h₂] at hz
  exact ⟨d,B,D,2,hd,hn,hp,hq,hs,hb,hc,hu,by simpa using hr,
    .inr ⟨rfl,eq_zero_of_pow_eq_zero hz⟩,x.clear hQ hn hc⟩

end DoublePlus

end J2.ThreeNinetyOne.Eleven
