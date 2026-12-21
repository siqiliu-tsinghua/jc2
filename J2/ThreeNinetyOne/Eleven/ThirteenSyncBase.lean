module

public import J2.ThreeNinetyOne.Eleven.ThirteenSyncPole
public import J2.ThreeNinetyOne.Eleven.ThirteenDiagonal

/-! # Transporting the first pole back to the normalized thirteenth power -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Thirteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Tangent
variable [CharZero K] [IsAlgClosed K] [CharP (ResidueField O) 7]

theorem Setup.base (y : Setup O f g h u v z c e U V Z) :
    Sync.Base O h (v/u-1) (z/u^2) c e (h.coeff 7-5) (h.coeff 3-3-2*(v/u-1)) := by
  obtain ⟨hu,rfl,rfl⟩ := y.diagonal
  have hv : Red O (v/u-1) 0 := by
    simpa only [div_eq_mul_inv,mul_inv_cancel₀ hu,sub_self] using
      (y.rv.mul (y.ru.inv hu)).sub (Red.one O)
  refine ⟨by rw [add_sub_cancel]; exact y.sys,y.root,y.first,by ring,by ring,hv,?_,?_,?_⟩
  · simpa only [div_eq_mul_inv,zero_mul] using y.rz.mul ((y.ru.pow 2).inv (pow_ne_zero _ hu))
  · have hr := y.root 7 (by decide)
    rw [shape,show entry 7 = 5 by decide,Int.cast_ofNat] at hr
    simpa using hr.sub (Red.ofNat O 5)
  have hr := y.root 3 (by decide)
  rw [shape,show entry 3 = 3 by decide,Int.cast_ofNat] at hr
  simpa using (hr.sub (Red.ofNat O 3)).sub ((Red.ofNat O 2).mul hv)

theorem Setup.pole (y : Setup O f g h u v z c e U V Z) : c ∉ O :=
  Sync.pole y.base

end Thirteen

end J2.ThreeNinetyOne.Eleven
