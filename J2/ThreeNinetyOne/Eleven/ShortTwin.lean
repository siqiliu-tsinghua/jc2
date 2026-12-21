module

public import J2.ThreeNinetyOne.Eleven.ShortProfile
import J2.Integral364.Lift
import J2.LogBlock.Mass

/-! # Separating the simple inner factor from the two sevenfold factors -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Short

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Septic
local notation "L" => Good.linear

variable {δ : K} {P Q : Polynomial (ResidueField O)}
open Tangent

variable {x : ℕ → ResidueField O}

variable {N : K[X]} {β : K} {W : Polynomial (ResidueField O)}

def twin (K : Type*) [Field K] : K[X] := L (-1)^7*L (-3)^7

theorem twin_ne : twin K ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (linear_ne _)) (pow_ne_zero _ (linear_ne _))

theorem twin_degree [CharP K 7] : (twin K).natDegree = 14 := by
  have hu (a : K) (ha : a ≠ 0) : (L a).natDegree = 1 := by
    rw [Good.linear,add_comm,← map_one (C (R:=K)),natDegree_linear ha]
  have h₃ : (3:K) ≠ 0 := fun h => (by decide : ¬ 7 ∣ 3) ((CharP.cast_eq_zero_iff K 7 3).mp h)
  rw [twin,natDegree_mul (pow_ne_zero _ (linear_ne _)) (pow_ne_zero _ (linear_ne _)),
    natDegree_pow,natDegree_pow,hu _ (by simp),hu _ (neg_ne_zero.mpr h₃)]

theorem twin_coprime [CharP K 7] :
    IsCoprime (twin K) (X^7*L 1*(X^21*L 1^3)) := by
  have hx : IsCoprime (twin K) X := by
    simpa using LogBlock.coprime_linear (t:=(0:K)) (A:=twin K) (by simp [twin,Good.linear])
  have hl : IsCoprime (twin K) (L 1) := by
    rw [show L (1:K) = X-C (-1) by simp [Good.linear,add_comm,sub_eq_add_neg]]
    apply LogBlock.coprime_linear
    have hn (n : ℕ) (h : ¬ 7 ∣ n) : (n:K) ≠ 0 := mt (CharP.cast_eq_zero_iff K 7 _).mp h
    norm_num [twin,Good.linear]
    exact hn 2097152 (by decide)
  exact (hx.pow_right.mul_right hl).mul_right (hx.pow_right.mul_right hl.pow_right)

variable [IsAlgClosed K] [CharP (ResidueField O) 7]

omit [CharP (ResidueField O) 7] in
theorem Profile.factor (pr : Profile O f g h r t l w v z c e W) :
    ∃ β N, Red O β 1 ∧ Good.dilate v⁻¹ t = L β*N ∧
      RedPoly O N (twin (ResidueField O)) ∧ N.natDegree ≤ 14 := by
  have st := pr.stage
  have ht := st.split.inner st.frame
  have he : leftShape (ResidueField O) = (X-C (-1))*twin (ResidueField O) := by
    rw [leftShape,mul_assoc,twin,show L (1:ResidueField O) = X-C (-1) by
      simp [Good.linear,add_comm,sub_eq_add_neg]]
  have hz : (leftShape (ResidueField O)).IsRoot (-1) := by rw [IsRoot.def,he]; simp
  obtain ⟨x,hx,hq⟩ := Integral364.lift ht st.frame.left_ne hz
  obtain ⟨s,hs⟩ := dvd_iff_isRoot.mpr hq
  obtain ⟨S,hS,hg⟩ := ((RedPoly.var O).sub hx.const).cancel (X_sub_C_ne_zero _) ht hs
  rw [hg] at he
  have hS' := mul_left_cancel₀ (X_sub_C_ne_zero _) he
  subst S
  have hn := hx.ne (neg_ne_zero.mpr one_ne_zero)
  refine ⟨-x⁻¹,C (-x)*s,by simpa using (hx.inv (neg_ne_zero.mpr one_ne_zero)).neg,?_,
    by simpa using hx.neg.const.mul hS,?_⟩
  · rw [hs,linear_at hn,mul_assoc,← mul_assoc (C _),← map_mul,neg_mul_neg,inv_mul_cancel₀ hn,
      map_one,one_mul]
  have ht' : t ≠ 0 := Good.ne_zero st.split.unit
  have hr : r.natDegree = 7 := st.split.degree.antisymm (le_natDegree_of_ne_zero
    (st.split.top ▸ one_ne_zero))
  have hd := st.source.df
  rw [st.split.product,natDegree_mul (Good.ne_zero st.split.one) ht',hr] at hd
  have hb := Good.dilate_degree t v⁻¹
  have hn' : s ≠ 0 := by
    intro h
    have hh := congrArg (fun p : K[X] => p.coeff 0) hs
    simp [coeff_dilate,st.split.unit,h] at hh
  rw [hs,natDegree_mul (X_sub_C_ne_zero _) hn',natDegree_X_sub_C] at hb
  exact (natDegree_C_mul_le ..).trans (by omega)

/-- The full derivative is divisible by seven in the valuation ring.
Both sevenfold factors can be treated together. -/
theorem Profile.derivative [CharZero K] (pr : Profile O f g h r t l w v z c e W)
    (he : Good.dilate v⁻¹ t = L β*N) (hN : RedPoly O N (twin (ResidueField O)))
    (hd : N.natDegree ≤ 14) :
    ∃ P, RedPoly O (C (7:K)⁻¹*Polynomial.derivative N) P := by
  have st := pr.stage
  have fr := st.frame
  let q := outer 7 v⁻¹ r*L β
  have hf : outer 7 v⁻¹ f = N*q := by
    dsimp [q,outer]
    rw [st.split.product,map_mul,he]
    ring
  obtain ⟨F,hF,hq⟩ := hN.cancel twin_ne fr.left hf
  have hq' : F = X^7*L 1 := by
    apply mul_left_cancel₀ twin_ne
    rw [← hq,leftShape,twin]
    ring
  subst F
  let a := 49*charge f g*(v⁻¹)^21
  have ha : a ≠ 0 := st.source.scalar fr.nz
  have ht := st.source.scaled fr.nz
  rw [hf] at ht
  have hh := Local.quotient (r:=N) (f:=q) (t:=1) (g:=outer 21 v⁻¹ g) ha (by rw [one_mul]; exact ht)
  rw [mul_one,Local.cut,derivative_one,mul_zero,sub_zero,mul_one,
    ← mul_assoc (C _),show C a⁻¹*5 = C (a⁻¹*5) by rw [map_mul,map_ofNat]] at hh
  have dl : (C (a⁻¹*5)*Polynomial.derivative N).natDegree < (twin (ResidueField O)).natDegree := by
    rw [twin_degree]
    exact (natDegree_C_mul_le ..).trans_lt ((natDegree_derivative_le _).trans_lt (by omega))
  obtain ⟨P,hP,_⟩ := Local.integral hN (hF.mul fr.right) ((RedPoly.var O).pow 48)
    twin_coprime twin_ne dl hh
  have hn : (5:ResidueField O) ≠ 0 := fun h =>
    (by decide : ¬7 ∣ 5) ((CharP.cast_eq_zero_iff _ 7 5).mp h)
  have hu := ((fr.seven.mul (charge_red st.source.small st.source.large)).mul
    ((Red.ofNat O 5).inv hn)).const.mul hP
  rw [← mul_assoc,← map_mul,show v⁻¹^21*7*charge f g*5⁻¹*(a⁻¹*5) = 7⁻¹ by
    have hn := (charge_red st.source.small st.source.large).ne (neg_ne_zero.mpr one_ne_zero)
    have hv := pr.nz
    dsimp [a]
    field_simp
    ring] at hu
  exact ⟨_,hu⟩

end Short

end J2.ThreeNinetyOne.Eleven
