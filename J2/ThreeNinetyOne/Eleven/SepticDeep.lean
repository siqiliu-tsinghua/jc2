module

public import J2.ThreeNinetyOne.Eleven.SepticPoles
public import J2.ThreeNinetyOne.Eleven.SepticGapEnd

/-! # Ratios forced by the full first variation of a twenty-first power -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Septic

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Tangent

/-- Remaining data after the first reduction of both response columns. -/
structure Deep (O : ValuationSubring K) (h : K[X]) (p q v z c e : K)
    (Y : ResidueField O) : Prop where
  sys : Simultaneous h v z c e
  shape : Match (Red O) 55 h.coeff (Joint.shape (ResidueField O) true)
  first : h.coeff 1 = 2*p
  seventh : h.coeff 7 = 6
  base : h.coeff 14 = 1+q
  small : Red O p 0
  pn : p ≠ 0
  ratio : Red O (7/p^14) 3
  middle : Red O (q/p^7) Y
  quadratic : Y = 2+5*Y^2
  shifted : Y+2 ≠ 0
  velocity : Red O (v/p) 1
  gap : Red O (z/p^2) 0
  left : Red O c 0

variable [CharZero K] [IsAlgClosed K] [CharP (ResidueField O) 7]

theorem setup (y : Simultaneous h v z c e)
    (h₇ : h.coeff 7 = (lead true:K))
    (hh : Match (Red O) 49 h.coeff (model (ResidueField O) true))
    (hv : Red O v 0) (hz : Red O z 0) :
    ∃ p q Y, Deep O h p q v z c e Y := by
  let p := h.coeff 1/2
  let q := h.coeff 14-1
  have h₁ : h.coeff 1 = 2*p := by unfold p; ring
  have h₁₄ : h.coeff 14 = 1+q := by unfold q; ring
  have hp : Red O p 0 := by
    have hr : Red O (h.coeff 1) 0 := by
      simpa [model,show sample true 1 = 0 from rfl] using hh 1 (by decide)
    refine hr.solve (Red.ofNat O 2) ?_ h₁.symm (mul_zero _)
    intro he
    have ht : (7:ResidueField O) = 0 := CharP.cast_eq_zero _ 7
    exact one_ne_zero (α:=ResidueField O) (by linear_combination ht-3*he)
  have hq : Red O q 0 := by
    have hr : Red O (h.coeff 14) 1 := by
      simpa [model,show sample true 14 = 1 from rfl] using hh 14 (by decide)
    simpa [q] using hr.sub (Red.one O)
  have h₆ : Match (Red O) 6 h.coeff (Joint.delta (ResidueField O)) := by
    intro i hi
    have hr := hh i (by omega)
    have ht : ∀ j : Fin 6, sample true j = if j.val = 0 then 1 else 0 := by decide +kernel
    have he : sample true i = if i = 0 then 1 else 0 := ht ⟨i,hi⟩
    simpa only [model,he,apply_ite Int.cast,Int.cast_one,Int.cast_zero,Joint.delta] using hr
  have hm := Joint.extend y hh
  obtain ⟨d,x,hn,hx⟩ := Slice.reduce y h₁ h₇ h₁₄ hm hp hq hv hz
  have w : Slice.Setup O h p q v z c e d x := ⟨y,h₆,hp,hq,hv,hz,hn,hx⟩
  obtain ⟨Y,hY,he,hy⟩ := w.next
  exact ⟨p,q,Y,y,hm,h₁,by simpa [lead] using h₇,h₁₄,hp,w.point_ne,w.ramified,hY,he,hy,
    w.slopes.1,w.slopes.2,w.survive.2⟩

theorem deep (x : Lifted O f g h u v z F G H U V Z)
    (hf : F = Good.linear 1^21) :
    ∃ h p q v z c e Y, Deep O h p q v z c e Y := by
  obtain ⟨rfl,rfl⟩ := Gap.zero x hf
  have hu : U ≠ 0 := by simpa using x.active
  obtain ⟨f',g',h',v',z',F',G',H',y,h₇,hh⟩ := normalize (tall:=true) x hf
  obtain ⟨l,c,e,hl,hs⟩ := simultaneous y
  have hv : Red O (v'/u) 0 := by
    simpa only [div_eq_mul_inv,zero_mul] using y.rv.mul (y.ru.inv hu)
  have hz : Red O (z'/u^2) 0 := by
    simpa only [div_eq_mul_inv,zero_mul] using y.rz.mul ((y.ru.pow 2).inv (pow_ne_zero _ hu))
  have hh' : Match (Red O) 49 l.coeff (model (ResidueField O) true) :=
    fun i hi => by rw [← hl.coeff hi]; exact hh i hi
  obtain ⟨p,q,Y,hY⟩ := setup hs ((hl.coeff (by decide : 7 < 49)).symm.trans h₇) hh' hv hz
  exact ⟨l,p,q,_,_,c,e,Y,hY⟩

end Septic

end J2.ThreeNinetyOne.Eleven
