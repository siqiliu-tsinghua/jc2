module

public import J2.ThreeNinetyOne.Eleven.CentralLast
public import J2.ThreeNinetyOne.Eleven.Central

/-! # Excluding the central branch of the positive double jump -/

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


variable {u v z : K} {U V Z : ResidueField O}
    [CharP (ResidueField O) 7] [CharZero K] [IsAlgClosed K]

theorem no_central (x : Lifted O f g h u v z F G H U V Z) (y : Chart O f g p q)
    (hp : Red O ((7:K)⁻¹*p) 4) (hq : Red O ((7:K)⁻¹*q) 3) : False := by
  obtain ⟨b,c,hb,hc,hr⟩ := y.precision hp hq
  have hn : (7:K)⁻¹ ≠ 0 := inv_ne_zero (by norm_num)
  exact central_rank (specialize x y (by decide : 5 ≤ 10) hn hn
    (central_columns x.root x.unit x.fifth y.large hb hc hr)
    (central_fifth x.root x.unit x.fifth y.large hb hc hr))

theorem noncentral (x : Lifted O f g h u v z F G H U V Z) (y : Chart O f g p q) :
    ∃ t E P Q R, Basis O t p q E P Q ∧ E ≠ 0 ∧ Q ≠ 0 ∧
      (P = 0 ∨ Q^2 = 4*P^3) ∧ RedPoly O (C (7:K)⁻¹*(g-cubic p q)) R := by
  obtain ⟨t,E,P,Q,R,hb,hn,hr,ha⟩ := y.restrict
  rcases ha with ⟨rfl,rfl⟩|⟨hq,hp⟩
  · rw [y.first_correction hb hn hr] at hr
    obtain ⟨hp,hq⟩ := y.central hb hn hr
    exact False.elim (no_central x y hp hq)
  exact ⟨_,_,_,_,_,hb,hn,hq,hp,hr⟩

end DoublePlus

end J2.ThreeNinetyOne.Eleven
