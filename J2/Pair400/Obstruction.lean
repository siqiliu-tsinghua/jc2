module

public import J2.Pair400.SixData
public import J2.Pair400.Model

/-! # 从模 31 的六行消元返回特征零 -/

@[expose] public section
noncomputable section
namespace J2.Pair400
open Polynomial TwoTwenty
open scoped Classical

variable {K : Type*} [Field K] {a b c d e u v w t z J : K}
    {f g k l F G H I U V W Z : K[X]} {i j r s m n N : ℕ}

open GD
variable {E : Type*} [Field E] {A : ValuationSubring K} {P Q R S : Polynomial A}
    {φ : A →+* E}

theorem Marked.obstruction [CharP K 31] (hk : Marked k) (hs : Feasible 5 20 k.coeff) :
    False := by
  obtain ⟨m,n,a,b,hm,hh⟩ := hk
  have ha := hm.ne
  have hy := (hs.congr (fun i hi => hh.coeff (by omega))).turn (inv_ne_zero ha)
  have hw := hm.scale (inv_ne_zero ha)
  have hc : weights a⁻¹ (bin m n a b).coeff = (Good.dilate a⁻¹ (bin m n a b)).coeff := by
    funext i
    rw [weights,Good.coeff_dilate]
  rw [hc,bin_scale,mul_inv_cancel₀ ha] at hy
  rw [mul_inv_cancel₀ ha] at hw
  cases hw with
  | ten => exact Six.eliminate hy (fun _ _ ht => by simp at ht) Six.checkedTen
  | two => exact Six.eliminate hy (fun _ _ ht => by simp at ht) Six.checkedTwo
  | mixed _ _ _ _ _ h => exact Six.eliminate hy (Six.mixed h) Six.checkedMixed

variable [IsAlgClosed K] [CharZero K]

theorem Feasible.reduce [CharP E 31] (φ : A →+* E) [IsLocalHom φ]
    (hs : Feasible (3/13) (9/2) (P.map A.subtype).coeff) :
    Feasible 5 20 (P.map φ).coeff := by
  obtain ⟨p,hp,hw⟩ := hs
  have hx : (31:E) = 0 := by exact_mod_cast CharP.cast_eq_zero E 31
  obtain ⟨n,hn,h₁⟩ := lift_ratio φ 3 13 5 (Good.natCast_nonzero (by decide) (by decide))
    (by push_cast; linear_combination 2*hx)
  obtain ⟨v,hv,h₂⟩ := lift_ratio φ 9 2 20 (Good.natCast_nonzero (by decide) (by decide))
    (by push_cast; linear_combination hx)
  obtain ⟨d,q,hq,hy⟩ := hp.normalize φ
  have ht : ShortRows n v P.coeff q := by
    apply ShortRows.of_map A.subtype A.subtype_injective
    rw [hq,hn,hv]
    push_cast
    exact (hw.scale d).congr (fun i _ => coeff_map ..)
  have hr := ht.map φ
  rw [h₁,h₂] at hr
  exact ⟨_,hy,hr.congr (fun i _ => (coeff_map ..).symm)⟩

theorem Root.obstruction (hk : Root k) (hs : Feasible (3/13) (9/2) k.coeff) : False := by
  obtain ⟨A,hA⟩ := Good.over_prime K (by decide : Nat.Prime 31)
  let B := IsLocalRing.ResidueField A
  let E := AlgebraicClosure B
  let φ := (algebraMap B E).comp (IsLocalRing.residue A)
  obtain ⟨a,P,hp⟩ := hk.model φ
  apply hp.active.obstruction
  apply Feasible.reduce φ
  refine (hs.turn hp.nz).congr fun i hi => ?_
  rw [hp.jet.coeff (by omega),Good.coeff_dilate,weights]
end J2.Pair400
