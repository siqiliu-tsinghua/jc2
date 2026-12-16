module

public import J2.TwinNine.Split
public import J2.CommonRow.Coefficient

/-! # One child fixes both the third residue and the shared leading coefficient -/

@[expose] public section
noncomputable section
namespace J2.TwinNine
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K]
    {P Q H R T U V W A B : Plane K} {f g l L : K[X]} {u v w z a b c δ J : K}
    {F : ℕ → Plane K → Plane K → Plane K}

/-- A fifth root of unity cannot supply the relative amplitude
required by the two terminal labels. -/
theorem incompatible (ha : a ≠ 0) (h : Eightfold.Angle.Opposite a b)
    (he : a^5 = b^5) : False := by
  unfold Eightfold.Angle.Opposite at h
  have hh : (49796000:K)*a^10 = 0 := by
    linear_combination
      (94849*b^4 - 133951*b^3*a + 140449*b^2*a^2 - 133951*b*a^3 + 94849*a^4)*h +
      (32533207*b^5 - 45945193*b^4*a + 53580400*b^3*a^2 - 53580400*b^2*a^3 +
        45945193*b*a^4 + 17262793*a^5)*he
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ ha) hh

variable [IsAlgClosed K]

theorem response {D E N q i j : ℕ} (step : Approach D E q i j)
    (h : Face 2 3 D E N P Q f J) (hz : f.rootMultiplicity z = 9)
    (hi : Index 2 3 D ((2+3)*D-E) P Q f i) (e : CommonRow.Expansion 2 3 F)
    (ht : First (F D P Q) i g) (hl : Law D (2*3*D) ((2+3)*D-E) f i g)
    (hv : Value (center z P) (center z Q) 18 180 j v) :
    ∃ d : K, d ≠ 0 ∧ Eightfold.Angle.Law (3*J) (amplitude f 9 z*d) v ∧
      455*d^5*amplitude g 15 z = -243*J*amplitude f 9 z := by
  obtain ⟨U,V,H,a,b,path,hg,t,hc,s,ha,hb,hne⟩ := resolve step h hz hi
  have hdata := step.data
  have hs := stage h hz path hg t hc s ha hb hne
  have ht' := (hv.shifts (by decide) path).next (by decide) t.ap t.bp t.first t.second
    (j := 3) (M := 30) (by omega) step.precision
  obtain ⟨G,hG,hd,hcoeff⟩ := e.split_at (j := 13) (l := 15) ht hl (by have := t.ap; omega)
    hz path hg t hc s (p := a) (by rw [ha]; decide) (by rw [ha]; decide) (by omega) (by omega)
  have hm := mul_ne_zero (C_ne_zero.mpr hs.hu) (monic_pair a b).ne_zero
  have ho := source_equation e hm hs.first hs.second hs.hn hs.equation hG
  refine ⟨a-b,sub_ne_zero.mpr hne,hs.angle ht',?_⟩
  rw [← hcoeff]
  exact separation hne hs.hu rfl hd ho

omit [IsAlgClosed K] [CharZero K] in
theorem amplitudes {m : ℕ} (hm : Odd m) (hf : f ≠ 0) (hz : z ≠ 0)
    (hd : f.natDegree = m+m) (h₀ : f.rootMultiplicity 0 = m)
    (h₁ : f.rootMultiplicity z = m) :
    amplitude f m z ≠ 0 ∧ amplitude f m 0 = -amplitude f m z := by
  have he := two_roots (GD.unit_monic hf) hz ((GD.unit_degree hf).trans hd)
    ((GD.unit_order hf _).trans h₀) ((GD.unit_order hf _).trans h₁)
  have hn := leadingCoeff_ne_zero.mpr hf
  have hu : f = X^m*(X-C z)^m*C f.leadingCoeff := by
    rw [← he,GD.unitLeading,mul_assoc,← map_mul,inv_mul_cancel₀ hn,map_one,mul_one]
  have ha : f = (X-C z)^m*(X^m*C f.leadingCoeff) := hu.trans (by ring)
  have hb : f = (X-C 0)^m*((X-C z)^m*C f.leadingCoeff) := by
    rw [map_zero,sub_zero,← mul_assoc]
    exact hu
  rw [amplitude_factor ha,amplitude_factor hb]
  simp only [eval_mul,eval_pow,eval_X,eval_sub,eval_C,zero_sub,hm.neg_pow,neg_mul]
  exact ⟨mul_ne_zero (pow_ne_zero _ hz) hn,trivial⟩

theorem noncancel (h : Face 2 3 30 5 18 P Q f J) (hz : z ≠ 0)
    (h₀ : f.rootMultiplicity 0 = 9) (h₁ : f.rootMultiplicity z = 9)
    (hi : Index 2 3 30 145 P Q f 130) (hv : AtIndex P Q 36 180 33 0) : False := by
  have he := two_roots h.monic hz h.degree h₀ h₁
  have hp : border P = C 1*((X-C 0)^18*(X-C z)^18) := by
    rw [h.first,he,mul_pow,← pow_mul,← pow_mul,map_zero,sub_zero,map_one,one_mul]
  obtain ⟨v,w,hv,hw,hh⟩ := AtIndex.split (k := 18) (l := 18) hv (by decide) (by decide)
    (by decide) one_ne_zero (Ne.symm hz) hp
  obtain ⟨F,G,e,t,l⟩ := hi.witness
  have hd := l.degree
  rw [h.degree] at hd
  have ha := l.orders (by decide) 0
  have hb := l.orders (by decide) z
  rw [h₀] at ha
  rw [h₁] at hb
  obtain ⟨hn,hf⟩ := amplitudes (by decide : Odd 9) h.monic.ne_zero hz h.degree h₀ h₁
  obtain ⟨hG,hg⟩ := amplitudes (by decide : Odd 15) t.ne hz (by omega) (by omega) (by omega)
  obtain ⟨a,ha',qa,ea⟩ := response approach h h₀ hi e t l hv
  obtain ⟨b,_,qb,eb⟩ := response approach h h₁ hi e t l hw
  rw [hf,neg_mul,← mul_neg] at qa
  rw [show w = -v by linear_combination -hh] at qb
  have ho := qa.opposite (mul_ne_zero (by norm_num) h.jn) qb
  have ho' := ho.scale hn
  rw [hf,hg] at ea
  refine incompatible (b := b) ha' ?_ ?_
  · simpa only [Eightfold.Angle.Opposite,neg_sq] using ho'
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (455:K) ≠ 0) hG)
  linear_combination -ea - eb

end J2.TwinNine
