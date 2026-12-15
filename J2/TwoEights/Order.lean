module

public import J2.TwoEights.Clock
public import J2.Poles.TwoContributors
public import J2.Eightfold.Sum

/-! # The twelfth coefficient survives both the single and the double octuple -/

@[expose] public section
noncomputable section
namespace J2.TwoEights
open Polynomial Poles Residue

open Eightfold
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R T : Plane K} {f S : K[X]} {J a b v : K}

theorem disjoint (h : Clock 3 11 f S 1) (hf : f.Monic) (hd : f.natDegree = 22)
    (hne : a ≠ b) (ha : f.rootMultiplicity a = 8) (hb : f.rootMultiplicity b = 8)
    (hc : Angle.Opposite (amplitude f 8 a) (amplitude f 8 b)) : False := by
  let H := (X-C a)*(X-C b)
  have hm : H.Monic := (monic_X_sub_C _).mul (monic_X_sub_C _)
  have dh : H.natDegree = 2 := by
    rw [show H = _ from rfl,(monic_X_sub_C _).natDegree_mul (monic_X_sub_C _),
      natDegree_X_sub_C,natDegree_X_sub_C]
  have hdv : H^8 ∣ f := by
    have hco := Residue.coprime_linear (z := a) (v := X-C b) (by simp [sub_ne_zero.mpr hne])
    rw [show H = _ from rfl,mul_pow]
    exact hco.pow.mul_dvd ((le_rootMultiplicity_iff hf.ne_zero).mp ha.ge)
      ((le_rootMultiplicity_iff hf.ne_zero).mp hb.ge)
  obtain ⟨Q,hQ⟩ := hdv
  have hq := (hm.pow 8).of_mul_monic_left (show (_*Q).Monic by rwa [← hQ])
  have dq : Q.natDegree = 6 := by
    rw [hQ,(hm.pow _).natDegree_mul hq,natDegree_pow,dh] at hd
    omega
  have hx (t : K) (ht : f.rootMultiplicity t = 8) : Q.eval t ≠ 0 := by
    rw [hQ,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hm.ne_zero) hq.ne_zero),
      order_pow hm.ne_zero] at ht
    have hl := order_le_degree Q t
    intro hz
    have := (rootMultiplicity_pos hq.ne_zero).mpr hz
    omega
  have h₁ : f = (X-C a)^8*((X-C b)^8*Q) := by rw [hQ,show H = _ from rfl,mul_pow,mul_assoc]
  have h₂ : f = (X-C b)^8*((X-C a)^8*Q) := by rw [h₁,mul_left_comm]
  rw [amplitude_factor h₁,amplitude_factor h₂,eval_mul,eval_mul,eval_pow,eval_pow,eval_sub,
    eval_sub,eval_X,eval_X,eval_C,eval_C,← neg_sub a b,neg_pow,show (-1:K)^8 = 1 by norm_num,
    one_mul] at hc
  exact opposite h hne h₁ dq (hx a ha) (hx b hb)
    (Angle.Opposite.scale hc (pow_ne_zero _ (sub_ne_zero.mpr hne)))

theorem angle (h : Face 2 3 11 3 22 P Q f J) (hz : f.rootMultiplicity a = 8)
    (hv : Value (center a P) (center a Q) 16 128 12 v) :
    Angle.Law (3*J) (amplitude f 8 a) v := by
  obtain ⟨F,hF,hn⟩ := order_factor h.monic.ne_zero a
  rw [hz] at hF
  obtain ⟨A,B,T,form,hT,hT',hdiv⟩ := (h.chart hz (by decide)).contribution
    h.first h.second (h.centered a) (a := 4) (b := 3) (d := 1)
    (by decide +kernel) (by decide) rfl rfl (by decide) rfl (by decide) hF hv
  rw [amplitude_factor hF]
  norm_num at form
  exact Angle.law form hn (mul_ne_zero (by norm_num) h.jn) hT hT' hdiv

theorem order (h : Face 2 3 11 3 22 P Q f J) (hz : f.rootMultiplicity a = 8)
    (ho : ∀ t, f.rootMultiplicity t ≤ 3 ∨ f.rootMultiplicity t = 8)
    (hw : Piece P Q T R 44 128) :
    X^12 ∣ slice R 43 ∧ (slice R 43).coeff 12 ≠ 0 := by
  have hn : 3*J ≠ 0 := mul_ne_zero (by norm_num) h.jn
  refine h.two_contributors hw hz (by decide) (by decide) ho (by decide)
    (by decide) (by decide) ?_ (fun _ hv => (angle h hz hv).nonzero hn) ?_
  · intro x hx i hi u hv
    obtain ⟨U,V,path,_,s⟩ := (h.chart hx (by decide)).forced
      (a := 4) (b := 3) (by decide +kernel) (by decide) rfl
    exact (hv.shifts (by decide) path).early (by decide) s.ap s.bp s.first s.second
      (by omega) (by decide)
  intro x hx ht u hu hv
  obtain ⟨S,hs⟩ := h.clock
  exact disjoint hs h.monic h.degree hx.symm hz ht
    ((angle h hz hu).opposite hn (angle h ht hv))

end J2.TwoEights
