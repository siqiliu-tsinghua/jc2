module

public import J2.Eleven375.Angle

/-! # The other cubic-root minor on the three reductions at 29 -/

@[expose] public section
noncomputable section
namespace J2.Sixteen380
open Polynomial Residue Poles
open scoped Classical

open ElevenFive Check.Lanes

variable {K : Type*} [Field K] {t : K} {f : K[X]} {m n i j : ℕ}

def firstMinor (p : K[X]) : K := p.coeff 4*p.coeff 6-p.coeff 5*p.coeff 5

def witness (i j : ℕ) : Form :=
  coeffForm i j 4 * coeffForm i j 6 - coeffForm i j 5 * coeffForm i j 5

variable [CharP K 29]

theorem numerical (u r H G : List ℤ) (v : ℕ)
    (h : (family m n t).coeff 29 = (v:K)*t^29)
    (hH : Form.test 29 (horner H - (coeffForm m n 29 - .int v * Form.power .fst 29)) = true)
    (hG : Form.test 29 (horner G - witness i j) = true)
    (he : Form.test 29 (horner r * horner H + horner u * horner G - 1) = true) :
    firstMinor (family i j t) ≠ 0 := by
  intro hz
  unfold firstMinor at hz
  let e : Form.Env K := ⟨t,0,fun _ => 0⟩
  have h₁ := Form.verified e (by decide : 0 < 29) (by decide) hH
  have h₂ := Form.verified e (by decide : 0 < 29) (by decide) hG
  have hh := Form.verified e (by decide : 0 < 29) (by decide) he
  have hx : e.x = t := rfl
  simp only [Form.eval_sub,Form.eval_mul,Form.eval_power,Form.eval_fst,
    Form.eval_int,Int.cast_natCast,coeffForm_eval,hx,h,sub_self,sub_zero] at h₁
  simp only [witness,Form.eval_sub,Form.eval_mul,coeffForm_eval,hx,hz,sub_zero] at h₂
  simp only [Form.eval_sub,Form.eval_add,Form.eval_mul,h₁,h₂,mul_zero,add_zero,
    zero_sub,neg_eq_zero] at hh
  change ((1:ℤ):K) = 0 at hh
  norm_num at hh

set_option maxHeartbeats 1800000 in
theorem reduced (h : Mark f t) : ∃ g, GD.Jet 1 3 8 f g ∧ firstMinor g ≠ 0 := by
  cases h with
  | positive t hh =>
    refine ⟨family 12 1 t,Eleven375.root (by decide) (by decide),?_⟩
    exact numerical (m := 20) (n := 21)
      [14,7,17,8,9,6,21,8,17,5,23,2,11,13,14,14,3,28,26,19,9,3,3,22,17,9,24,1,5]
      [9,20]
      [0,0,0,0,0,0,0,0,0,15,12,27,19,23,23,22,2,21,3,8,6,23,0,0,0,0,0,0,0,28]
      [27,1,4] 1 (by simpa using hh)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  | negative t hh =>
    refine ⟨family 20 1 t,Eleven375.root (by decide) (by decide),?_⟩
    exact numerical (m := 14) (n := 21)
      [14,2,25,0,3,17,24,0,11,14,1,0,21,3,23,10,25,8,12,13,4,21,14,8,1,19,3,10,23]
      [4,9]
      [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,19,15,23,18,21,16,0,0,0,0,0,0,0,28]
      [27,21,13] 1 (by simpa using hh)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  | mixed t _ _ hh =>
    refine ⟨family 12 20 t,Eleven375.root (by decide) (by decide),?_⟩
    exact numerical (m := 20) (n := 14)
      [14,24,16,6,5,14,6,22,25,9,27,16,20,11]
      [5,25,21,22,17,18,8,26,6,27]
      [0,0,0,0,0,0,0,0,0,1,10,24,7,28,18]
      [27,20,26,8,15,11,15,8,26,20,27] 0 (by simpa using hh)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

end J2.Sixteen380

namespace J2.Sixteen380
open Polynomial
open ElevenFive GD Good IsLocalRing

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {J : K} {f g l : K[X]}

omit [IsAlgClosed K] [CharZero K] in
theorem dilated (l : K[X]) (d : K) : firstMinor (Good.dilate d l) = firstMinor l*d^10 := by
  simp only [firstMinor,coeff_dilate]
  ring

theorem nonzero (h : Pure f g J) (hl : Jet 1 3 8 f l) : firstMinor l ≠ 0 := by
  obtain ⟨V,hV⟩ := over_prime K (by decide : Nat.Prime 29)
  let E := AlgebraicClosure (ResidueField V)
  let ι := algebraMap (ResidueField V) E
  let φ := ι.comp (residue V)
  obtain ⟨d,F,G,L,_,hF,_,hs⟩ := h.reduce φ
  obtain ⟨a,t,ha,hm⟩ := hs.classify
  obtain ⟨T,hT,ht⟩ := reduced hm
  have hu : IsUnit ((3:ℕ):V) := by
    rw [← residue_ne_zero_iff_isUnit,map_natCast]
    exact natCast_nonzero (p := 29) (by decide) (by decide)
  obtain ⟨b,hb⟩ := hu.exists_right_inv
  have hj : Jet 1 3 8 (F.map V.subtype) (Good.dilate d l) := by
    rw [hF]
    exact jet_dilate hl d
  have hk := jet_dilate hT a⁻¹
  have hz : Good.dilate a⁻¹ (Good.dilate a (F.map φ)) = F.map φ := by
    ext i
    rw [coeff_dilate,coeff_dilate,mul_assoc,← mul_pow,mul_inv_cancel₀ ha,one_pow,mul_one]
  rw [hz] at hk
  let D := approx 1 3 b F 8
  let c : V := D.coeff 4*D.coeff 6-D.coeff 5*D.coeff 5
  have h₁ : V.subtype c = firstMinor (Good.dilate d l) := by
    unfold c D firstMinor
    rw [map_sub,map_mul,map_mul,approx_coeff _ _ hb hj 4 (by decide),
      approx_coeff _ _ hb hj 6 (by decide),approx_coeff _ _ hb hj 5 (by decide)]
  have h₂ : φ c = firstMinor (Good.dilate a⁻¹ T) := by
    unfold c D firstMinor
    rw [map_sub,map_mul,map_mul,approx_coeff _ _ hb hk 4 (by decide),
      approx_coeff _ _ hb hk 6 (by decide),approx_coeff _ _ hb hk 5 (by decide)]
  intro he
  rw [dilated,he,zero_mul] at h₁
  rw [show c = 0 from Subtype.ext h₁,map_zero,dilated] at h₂
  exact mul_ne_zero ht (pow_ne_zero _ (inv_ne_zero ha)) h₂.symm

end J2.Sixteen380
