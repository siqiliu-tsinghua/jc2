module

public import J2.Fourteen392.Amplitudes

/-! # 从近单根的斜率得到末行所需的立方幅 -/

@[expose] public section
noncomputable section
namespace J2.Fourteen392.Place
open Polynomial Orbit360 Check.Horner Check.Packed Check.Lanes.Quotient


variable {K R : Type*} [Field K] {x : K} {c : Plan}

open ClockReduction
open scoped Classical

variable [CharP K 29] {ι : Type*} {Y R : ι → K} {V : Finset ι}
  {J b : K} {i : ι} {L : K[X]} {p : Shape K} {big : Bool}

theorem positions (hp : Positions 1 5 L ∨ Positions 3 8 L) :
    ∃ big b, monicVal b (locus big) = 0 ∧ L = (site big b).poly ∧
      L.natDegree = (if big then 3 else 1) := by
  rcases hp with h|h
  · refine ⟨false,L.coeff 0,single h,?_,h.degree⟩
    have hl : L.coeff 1 = 1 := by rw [← h.degree,coeff_natDegree,h.monic.leadingCoeff]
    conv_lhs => rw [L.as_sum_range_C_mul_X_pow,h.degree]
    simp [site,Shape.poly,Finset.sum_range_succ,hl]
  · obtain ⟨hb,ha,hc⟩ := three h
    refine ⟨true,L.coeff 1,hb,?_,h.degree⟩
    have hl : L.coeff 3 = 1 := by rw [← h.degree,coeff_natDegree,h.monic.leadingCoeff]
    conv_lhs => rw [L.as_sum_range_C_mul_X_pow,h.degree]
    simp [site,Shape.poly,Finset.sum_range_succ,hl,ha,hc]

omit [CharP K 29] in
theorem Shape.at_zero (p : Shape K) : p.poly.eval 0 = p.c := by simp [Shape.poly]

omit [CharP K 29] in
theorem Shape.at_one (p : Shape K) : p.poly.eval 1 = p.total := by simp [Shape.poly,Shape.total]

omit [CharP K 29] in
theorem cubic_eq (r s t : K) :
    (cubic r s t).poly = (X-C r)*(X-C s)*(X-C t) := by
  simp only [cubic,Shape.poly,map_neg,map_add,map_mul,map_one]
  ring

omit [CharP K 29] in
theorem Shape.deriv (p : Shape K) (r : K) :
    eval r (derivative p.poly) = p.b+2*p.a*r+3*p.e*r^2 := by
  simp [Shape.poly,derivative_mul,derivative_pow]
  ring

theorem amplitude (h : Chord V Y R J) (hi : i ∈ V) :
    ((Y i)⁻¹^4*R i)^3 * ((Y i*(Y i-1))^4 * eval (Y i) (derivative (sites V Y)))^4 =
      12*J*(eval 0 (sites V Y))^4 := by
  have hn := h.nz i hi
  have hh := h.simple i hi
  have hp := CharP.cast_eq_zero K 29
  norm_num at hp
  calc
    _ = R i^3 * slope (sites V Y) (Y i)^4 := by
      unfold slope
      field_simp
    _ = _ := by
      linear_combination -12*hh + 5*R i^3*slope (sites V Y) (Y i)^4*hp

omit [CharP K 29] in
theorem note_eq (h : Chord V Y R J) (hi : i ∈ V) (k) (hk : k < 5) :
    (Y i)⁻¹^(4-k)*R i = Y i^k*((Y i)⁻¹^4*R i) := by
  have hn := h.nz i hi
  rw [← mul_assoc,show (Y i)⁻¹^4 = (Y i)⁻¹^k * (Y i)⁻¹^(4-k) by
    rw [← pow_add,Nat.add_sub_of_le (by omega : k ≤ 4)],← mul_assoc,show (Y i)⁻¹^k = (Y i^k)⁻¹ by rw [inv_pow],
    mul_inv_cancel₀ (pow_ne_zero _ hn),one_mul]

theorem amps_one (h : Chord V Y R J) (hn : V.card = 1)
    (he : sites V Y = (site false b).poly) : Amps false (site false b) J (notes V Y R) := by
  obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp hn
  have hi : i ∈ ({i} : Finset ι) := by simp
  have hb : Y i = -b := by
    have hh := congrArg (eval (0 : K)) he
    simp [sites,Shape.at_zero,site] at hh
    exact neg_eq_iff_eq_neg.mp hh
  refine ⟨(Y i)⁻¹^4*R i,?_,fun k hk => ?_⟩
  · have hh := amplitude h hi
    rw [he,Shape.at_zero,Shape.deriv] at hh
    simp only [site,Bool.false_eq_true,ite_false,fac,num,Nat.cast_ofNat] at hh ⊢
    rw [show b*(b+1) = Y i*(Y i-1) by rw [hb]; ring]
    simpa using hh
  · simp only [notes,Finset.sum_singleton,note_eq h hi k hk]
    change Y i^k*((Y i)⁻¹^4*R i) = (-b)^k*((Y i)⁻¹^4*R i)
    rw [hb]

theorem amps_three (h : Chord V Y R J) (hn : V.card = 3)
    (he : sites V Y = (site true b).poly) : Amps true (site true b) J (notes V Y R) := by
  obtain ⟨i,j,k,hij,hik,hjk,rfl⟩ := Finset.card_eq_three.mp hn
  have heq : sites {i,j,k} Y = (cubic (Y i) (Y j) (Y k)).poly := by
    simp [sites,cubic_eq,hij,hik,hjk,mul_assoc]
  have hshape : site true b = cubic (Y i) (Y j) (Y k) := by
    have e := he.symm.trans heq
    have hc := congrArg (fun f : K[X] => f.coeff 0) e
    have hb := congrArg (fun f : K[X] => f.coeff 1) e
    have ha := congrArg (fun f : K[X] => f.coeff 2) e
    simp [Shape.poly,coeff_C_mul,coeff_X_pow,coeff_X] at ha hb hc
    exact Shape.mk.injEq .. |>.mpr ⟨hc,hb,ha,rfl⟩
  rw [hshape]
  let u := fun i => (Y i)⁻¹^4*R i
  have ha (l) (hl : l ∈ ({i,j,k} : Finset ι)) :
      Power (cubic (Y i) (Y j) (Y k)) J (Y l) (u l) := by
    have ht := amplitude h hl
    rw [heq,Shape.at_zero,Shape.deriv] at ht
    simpa [Power,denominator,fac,cubic,num,u] using ht
  have hi : i ∈ ({i,j,k} : Finset ι) := by simp
  have hj : j ∈ ({i,j,k} : Finset ι) := by simp
  have hk : k ∈ ({i,j,k} : Finset ι) := by simp
  refine ⟨Y i,Y j,Y k,u i,u j,u k,rfl,ha i hi,ha j hj,ha k hk,fun n hn => ?_⟩
  simp [-inv_pow,notes,hij,hik,hjk,note_eq h hi n hn,note_eq h hj n hn,note_eq h hk n hn,u,add_assoc]

end J2.Fourteen392.Place
