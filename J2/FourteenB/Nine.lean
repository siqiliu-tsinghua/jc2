module

public import J2.FourteenB.Terminal
public import J2.LogBlock.Outer

/-! # Reversal of a centered ninefold block modulo the first 841 powers -/

@[expose] public section
noncomputable section
namespace J2.FourteenB
open Polynomial IsLocalRing Good LogBlock Fourteen

section
variable {R : Type*} [CommRing R] {d a b c u v : R} {f : R[X]}

def Tail (d : R) (f : R[X]) : Prop :=
  ∀ i : ℕ, i ≤ 3 → d ∣ f.coeff i - f.coeff 4*f.coeff (5+i)

theorem shape (hm : f.Monic) (hp : f.natDegree = 9) (hc : f.coeff 8 = 0)
    (h : Tail 0 f) :
    f = (X^4+C (f.coeff 7)*X^2+C (f.coeff 6)*X+C (f.coeff 5))*
      (X^5+C (f.coeff 4)) := by
  have hl (i : ℕ) (hi : i ≤ 3) : f.coeff i = f.coeff 4*f.coeff (5+i) :=
    sub_eq_zero.mp (zero_dvd_iff.mp (h i hi))
  have h₉ := hm.coeff_natDegree
  rw [hp] at h₉
  conv_lhs => rw [f.as_sum_range_C_mul_X_pow,hp]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,hl 0 (by decide),hl 1 (by decide),
    hl 2 (by decide),hl 3 (by decide),show 5+3=8 by decide,h₉,hc,map_one,map_mul,map_zero]
  ring

theorem reflect_product [CharP R 5] :
    reflect 9 (taylor a ((X^4+C u*X^2+C v*X+C c)*(X^5+C b))) =
      bent a u v c * (1+C (a^5+b)*X^5) := by
  let A := (X+C a)^4+C u*(X+C a)^2+C v*(X+C a)+C c
  have he : taylor a ((X^4+C u*X^2+C v*X+C c)*(X^5+C b)) =
      A*(X^5+C (a^5+b)) := by
    simp only [A,taylor_apply,mul_comp,add_comp,pow_comp,C_comp,X_comp,
      add_pow_char _ _ 5,map_add,map_pow,add_assoc]
  have ha : A.natDegree ≤ 4 := by unfold A;compute_degree!
  have hb : (X^5+C (a^5+b)).natDegree ≤ 5 := by compute_degree!
  rw [he,show 9 = 4+5 by decide,reflect_mul _ _ ha hb,
    reflect_add (f:=X^5),reflect_C]
  have hX : reflect 5 (X^5:R[X]) = 1 := by
    simp
  rw [hX]
  congr 1
  unfold A bent
  rw [reflect_add,reflect_add,reflect_add,reflect_C,reflect_linear,
    reflect_C_mul,reflect_C_mul,reflect_inside a (by decide : 2 ≤ 4)]
  have hh := reflect_inside a (by decide : 1 ≤ 4)
  rw [pow_one,pow_one] at hh
  rw [hh]
  ring

end

variable {K : Type*} [Field K] {O : ValuationSubring K}
local notation "red" => residue O
local notation "E" => ResidueField O
variable {s : Setup O} {P Q U V A B : O[X]} {a b c d ρ : O} {t : ResidueField O} {i j k n m e : ℕ}
variable {u v x y z l τ : O} {r : Gauge O 2200}


theorem tail_map (w : Zoom 0 P Q (5*s.u) U) (hp : P.natDegree = 9)
    (hq : Q.natDegree = 5) (ht : Tail w.d w.F) (r : Gauge O 2200) :
    Tail 0 (P.map (proj r.π 841)) := by
  intro i hi
  have hd := w.order_dvd
  rw [hp,hq] at hd
  rw [coeff_map,coeff_map,coeff_map,← map_mul,← map_sub,zero_dvd_iff,vanish,
    w.first.coeff w.nz,w.first.coeff w.nz 4,w.first.coeff w.nz (5+i),hp,
    mul_mul_mul_comm (w.ρ^(9-4)),← pow_add,show 9-4+(9-(5+i)) = 9-i by omega,← mul_sub]
  exact r.outer hd (by decide) (by unfold height;omega) (by unfold height;omega) (ht i hi)

structure Bounds (r : Gauge O 2200) (P : O[X]) : Prop where
  second : r.π^338 ∣ P.coeff 7
  third : r.π^507 ∣ P.coeff 6
  fourth : r.π^676 ∣ P.coeff 5

variable [CharZero K] [IsAlgClosed K] [CharP (ResidueField O) 5]

theorem orders (w : Zoom 0 P Q (5*s.u) U) (hp : P.natDegree = 9)
    (hq : Q.natDegree = 5) (hm : P.Monic) (hc : P.coeff 8 = 0)
    (ha : red a = 1) (hf : ExactFourth (s.f.map red))
    (hA : Fixed 2 9 (5*s.u) A) (he : s.F = A*taylor a P)
    (ht : Tail w.d w.F) (hl : Bounds r P) : Orders r P := by
  obtain ⟨hb,hk⟩ := origin r s hA
  have h₀ : red (P.coeff 4) = 0 := by
    rw [w.first.coeff w.nz,hp,map_mul,map_pow,w.rz,zero_pow (by decide),zero_mul]
  have h₅ : red (a^5+P.coeff 4) = 1 := by rw [map_add,h₀,add_zero,map_pow,ha,one_pow]
  let φ := proj r.π 841
  let := cut_nontrivial r.low (by decide : 0 < 841)
  let := r.char (by decide : 0 < 841) (by decide)
  have hs : s.f = reflect 9 (taylor a P)*reflect 2 A := by
    rw [← reflect_reflect (N:=11) (p:=s.f),← Setup.F,he,show 11 = 2+9 by decide,
      reflect_mul _ _ hA.size.le (by rw [natDegree_taylor,hp]),mul_comm]
  have hh : Pattern s r 841 a (a^5+P.coeff 4) (A.coeff 1) (A.coeff 0)
      (P.coeff 7) (P.coeff 6) (P.coeff 5) := by
    refine ⟨by decide,by decide,ha,.inl h₅,hb,hk,hl.second,hl.third,hl.fourth,?_⟩
    have hp' := shape (hm.map φ) (by rw [hm.natDegree_map,hp])
      (by rw [coeff_map,hc,map_zero]) (tail_map w hp hq ht r)
    rw [hs,reflect_two hA.monic hA.size,Polynomial.map_mul,← reflect_map,map_taylor,hp',reflect_product]
    unfold φ
    simp only [bent,form,coeff_map,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
      Polynomial.map_one,map_C,map_X,map_add,map_pow]
    ring
  exact ⟨(hh.one h₅ hf).1,(hh.one h₅ hf).2.1,(hh.one h₅ hf).2.2⟩

omit [CharZero K] [IsAlgClosed K] in
theorem whole (r : Gauge O 2200) (s : Setup O) (w : Zoom 0 P Q (5*s.u) U)
    (hp : P.natDegree = 9) (hq : Q.natDegree = 5) (hd : red w.d ≠ 0) :
    Tail w.d w.F ∧ Bounds r P := by
  have hh := w.level s.unit hd
  rw [hp,hq] at hh
  have hρ := r.bound hh.dvd (by decide) (by decide : 169*height 0 9 5 ≤ 2200)
  exact ⟨fun _ _ => ((residue_ne_zero_iff_isUnit _).mp hd).dvd,
    w.first.divides w.nz hρ (by rw [hp]),w.first.divides w.nz hρ (by rw [hp]),
    w.first.divides w.nz hρ (by rw [hp])⟩

end J2.FourteenB
