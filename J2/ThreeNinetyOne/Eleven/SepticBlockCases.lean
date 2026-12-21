module

public import J2.ThreeNinetyOne.Eleven.SepticBlockZero

/-! # The two possible linear systems at the higher scale -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Septic

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Tangent Check.Packed Check.LinearMod

namespace Block

variable {Y : ResidueField O} {δ ρ : K} {x : ℕ → ResidueField O}

def link (i : ℕ) := 2*(i-9)

def Integral (x : ℕ → K) (a : K) : Prop :=
  ∀ i < 15, image x (74+i) + (fifth i:K)*x 5 + (link i:K)*image x (58+(i+1))
    - a*image x (89+i) = 0

def Polar (x : ℕ → K) : Prop :=
  ∀ i < 15, image x (89+i) - ((extra i:K)+(link i:K)*(shift (i+1):K))*x 5 = 0

def Common (x : ℕ → K) : Prop := (∀ i < 68, image x i = 0) ∧ x 4 = 0 ∧ x 6 = 0

variable [CharZero K] [CharP (ResidueField O) 7] (y : Deep O h p q v z c e Y)

include y

omit [CharZero K] in
theorem tail {R S : ℕ → ResidueField O}
    (hr : ∀ i < 16, Red O (d*row2 h.coeff 1 v z c i) (R i))
    (hs : ∀ i < 15, Red O (d*row3 h.coeff 1 v z e i) (S i))
    (hi : i < 15) : S i + (link i:ResidueField O)*R (i+1) = 0 := by
  by_cases h₀ : i < 9
  · have he := (hs i hi).eq (Red.zero O) (by rw [y.sys.three i h₀,mul_zero])
    simp [link,show i-9 = 0 by omega,he]
  have hh : Match (Red O) 6 h.coeff (Joint.delta (ResidueField O)) := by
    have ht : ∀ j : Fin 6, Joint.entry true j = if j.val = 0 then 1 else 0 := by decide +kernel
    intro j hj
    have he : Joint.entry true j = if j = 0 then 1 else 0 := ht ⟨j,hj⟩
    simpa only [Joint.shape,he,apply_ite Int.cast,Int.cast_one,Int.cast_zero,Joint.delta]
      using y.shape j (by omega)
  have hv : Red O v 0 := by
    simpa only [div_mul_cancel₀ _ y.pn,one_mul] using y.velocity.mul y.small
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h₀)
  have he := Joint.flat_joint (R := fun k => R (10+k)) (S := fun k => S (9+k))
    hh hv (fun k hk => hr _ (by omega)) (fun k hk => hs _ (by omega))
    (by omega : j < 6) (y.sys.six j (by omega))
  simpa only [link,Nat.add_sub_cancel_left,Nat.cast_mul,Nat.cast_ofNat,
    show 9+j+1 = 10+j by omega] using he

theorem integral (he : Red O e A) (hr : Scaled O h p q v z c 0 1 d x) :
    Common x ∧ Integral x A := by
  have hc : Series.Control O (point p q v z 0) Y := by simpa using control y (Red.zero O)
  have h₄ := (hr 4 (by decide)).eq (Red.zero O)
    (show d*(p*0) = 0 by ring)
  refine ⟨⟨fun _ => vanish y hr hc,h₄,mid y hr hc⟩,?_⟩
  have h₅ : Red O (d*(7*p^5)) (x 5) := by
    simpa only [one_pow,mul_one] using
      (show Red O (d*(7*p^5*1^2)) (x 5) from hr 5 (by decide))
  have h₆ : Red O (d*(7*p^6)) 0 := by
    convert h₅.mul y.small using 1
    · ring
    rw [mul_zero]
  have hl (j : ℕ) (hj : j < 16) :
      Red O (d*row2 h.coeff 1 v z c j) (image x (58+j)) := by
    simpa only [mul_zero,sub_zero] using left_red y hr hc hj
  have hs (j : ℕ) (hj : j < 15) : Red O (d*row3 h.coeff 1 v z e j)
      (image x (74+j) + (fifth j:ResidueField O)*x 5 - A*image x (89+j)) := by
    have ht := (((middle_red y hr hc hj).add ((Red.nat O (fifth j)).mul h₅)).add
      ((Red.nat O (sixth j)).mul h₆)).sub (he.mul (right_red y hr hc hj))
    convert ht using 1
    · unfold row3 residual
      ring
    rw [mul_zero,add_zero]
  intro i hi
  have ht := tail y hl hs hi
  linear_combination ht

theorem polar (hδ : Red O δ 0) (he : δ*e = 1)
    (hr : Scaled O h p q v z c (7*p^5*δ) δ d x) :
    Common x ∧ Polar x := by
  have hc := control y hδ
  have h₄ := fourth y hr hc rfl
  refine ⟨⟨fun _ => vanish y hr hc,h₄,mid y hr hc⟩,?_⟩
  have h₅ : Red O (d*(7*p^5*δ^2)) (x 5) := hr 5 (by decide)
  have h₆ : Red O (d*(p*(7*p^5*δ))) 0 := by
    rw [← h₄]
    exact hr 4 (by decide)
  have hl (j : ℕ) (hj : j < 16) :
      Red O (d*δ*row2 h.coeff 1 v z c j) ((shift j:ResidueField O)*x 5) := by
    convert (hδ.mul (left_red y hr hc hj)).add ((Red.nat O (shift j)).mul h₅) using 1
    · ring
    rw [zero_mul,zero_add]
  have hs (j : ℕ) (hj : j < 15) : Red O (d*δ*row3 h.coeff 1 v z e j)
      ((extra j:ResidueField O)*x 5 - image x (89+j)) := by
    have ht := (((hδ.mul (middle_red y hr hc hj)).add ((Red.nat O (extra j)).mul h₅)).add
      ((Red.nat O (sixth j)).mul h₆)).sub (right_red y hr hc hj)
    convert ht using 1
    · unfold row3 residual
      linear_combination -d*high3 h.coeff j*he
    rw [zero_mul,zero_add,mul_zero,add_zero]
  intro i hi
  have ht := tail y hl hs hi
  linear_combination -ht

theorem cases [IsAlgClosed K] : ∃ w : ℕ → ResidueField O,
    (∃ i < 61, w i ≠ 0) ∧ Common w ∧ ((∃ A, Integral w A) ∨ Polar w) := by
  by_cases he : e ∈ O
  · obtain ⟨A,hA⟩ := Red.exists_of_mem he
    obtain ⟨d,w,hr,hn⟩ := scale O h p q v z c 0 1 y.pn
    obtain ⟨ha,hb⟩ := integral y hA hr
    exact ⟨w,hn,ha,.inl ⟨A,hb⟩⟩
  have hn : e ≠ 0 := fun h₀ => he (h₀ ▸ O.zero_mem)
  obtain ⟨d,w,hr,h₁⟩ := scale O h p q v z c (7*p^5*e⁻¹) e⁻¹ y.pn
  obtain ⟨ha,hb⟩ := polar y (Red.reciprocal he) (inv_mul_cancel₀ hn) hr
  exact ⟨w,h₁,ha,.inr hb⟩

end Block

end Septic

end J2.ThreeNinetyOne.Eleven
