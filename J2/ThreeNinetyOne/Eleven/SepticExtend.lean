module

public import J2.ThreeNinetyOne.Eleven.SepticJoint
public import J2.ThreeNinetyOne.Eleven.SepticRoot

/-! # The extra six root coefficients in residue characteristic seven -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Septic

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Tangent
namespace Joint

/-- The additional entry at index 49 is fixed by the fourth power. -/
def entry (tall : Bool) (j : ℕ) : ℤ :=
  if j < 49 then sample tall j else if j = 49 then (if tall then 1 else 5) else 0

def shape (K : Type*) [Field K] (tall : Bool) (j : ℕ) : K := entry tall j

variable {tall : Bool}

theorem cast_shape (K : Type*) [Field K] (tall : Bool) (j : ℕ) :
    pow4 (shape K tall) j = ((pow4 (entry tall) j:ℤ):K) := by
  have hr : Rules (fun (a : ℤ) (b : K) => b = a) :=
    ⟨fun i => by simp,fun h g => by rw [h,g,Int.cast_add],
      fun h g => by rw [h,g,Int.cast_sub],fun h g => by rw [h,g,Int.cast_mul]⟩
  exact hr.fourth (n:=j+1) (r:=entry tall) (s:=shape K tall)
    (fun _ _ => rfl) j (Nat.lt_succ_self j)

set_option maxRecDepth 2048 in
set_option maxHeartbeats 900000 in
theorem extra_entries (tall : Bool) :
    ∀ j : Fin 6, pow4 (entry tall) (49+j.val) % 7 = 0 := by
  cases tall <;> decide +kernel

theorem shift_four (hh : h.coeff 0 = 1) (a : K) (hi : 0 < i) :
    ((h+X^i*C a)^4).coeff i = (h^4).coeff i + 4*a := by
  let q := h+X^i*C a
  have he : q.coeff 0 = 1 := by simp [q,hi.ne,hh]
  have ht : q^4 - h^4 = X^i*(C a*(q^3+q^2*h+q*h^2+h^3)) := by unfold q; ring
  have hb := congrArg (fun f : K[X] => f.coeff (0+i)) ht
  rw [coeff_sub,coeff_X_pow_mul,coeff_C_mul,zero_add] at hb
  rw [coeff_zero_eq_eval_zero] at he hh
  simp only [coeff_zero_eq_eval_zero,eval_add,eval_mul,eval_pow,he,hh] at hb
  change (q^4).coeff i = _
  linear_combination hb

variable [CharP (ResidueField O) 7]

theorem extend (x : Simultaneous h v z c e)
    (hh : Match (Red O) 49 h.coeff (model (ResidueField O) tall)) :
    Match (Red O) 55 h.coeff (shape (ResidueField O) tall) := by
  intro i hi
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hn : i < 49
    · simpa only [shape,entry,ite_eq_left hn,model] using hh i hn
    let a : K := entry tall i
    let g := h+X^i*C (a-h.coeff i)
    have hg : Match (Red O) (i+1) g.coeff (shape (ResidueField O) tall) := by
      intro j hj
      by_cases hji : j = i
      · subst j
        simpa [g,coeff_X_pow_mul',a,shape] using Red.int O (entry tall i)
      simpa [g,coeff_X_pow_mul',show ¬ i ≤ j by omega] using ih j (by omega) (by omega)
    have hr := (residue_rules O).fourth hg i (Nat.lt_succ_self _)
    have h₇ : ((pow4 (entry tall) i : ℤ):ResidueField O) = 0 := by
      have ha := extra_entries tall ⟨i-49,by omega⟩
      dsimp only at ha
      rw [Nat.add_sub_cancel' (by omega)] at ha
      obtain ⟨k,hk⟩ := Int.dvd_of_emod_eq_zero ha
      have hb : (7:ResidueField O) = 0 := CharP.cast_eq_zero _ 7
      rw [hk,Int.cast_mul,Int.cast_ofNat,hb,zero_mul]
    rw [cast_shape,h₇,pow4_eq] at hr
    unfold g at hr
    rw [shift_four x.one _ (by omega),x.fourth _ (by omega) hi,zero_add] at hr
    have hu := hr.mul ((Red.ofNat O 4).inv (char_ne 4 (by decide)))
    have hm := (Red.int O (entry tall i)).sub hu
    rw [zero_mul,sub_zero] at hm
    change Red O _ (_:ResidueField O) at hm
    change Red O (h.coeff i) (entry tall i)
    unfold a at hm
    have hn : (4:K) ≠ 0 := (Red.ofNat O 4).ne (char_ne 4 (by decide))
    convert hm using 1
    field_simp
    ring

end Joint

end Septic

end J2.ThreeNinetyOne.Eleven
