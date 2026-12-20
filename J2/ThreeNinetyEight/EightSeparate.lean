module

public import J2.Octuple.Pair
public import J2.MomentOrder.Probe

/-! # Separating a pair of eightfold roots in the fourth coefficient -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyEight
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R T U V W G : Plane K} {z w a b J v : K} {f : K[X]} {i j : ℕ}

open Octuple Eightfold Hankel Minors MomentOrder

/-- A factor of order four kills the second site in row four. At the
first site the remaining cubic vanishing reads the nonzero third trace. -/
theorem separate_pair {n : ℕ} (h : Face 2 3 3 2 n P Q f J) (hn : 32 < 2*n)
    (hne : z ≠ w) (hz : f.rootMultiplicity z = 8) (hw : f.rootMultiplicity w = 8)
    (hr : ∀ t, t ≠ z → t ≠ w → f.rootMultiplicity t ≤ 1)
    (zero : ∀ j < 8, Probe P (y K^j*Q) (border P) (2*n) 30 4 0) : False := by
  have hp : Pair P Q (2*n) z w := by
    refine ⟨hn,hne,?_,?_,?_,h.source⟩
    · rw [h.first,order_pow h.monic.ne_zero,hz]
    · rw [h.first,order_pow h.monic.ne_zero,hw]
    intro t h₁ h₂
    rw [h.first,order_pow h.monic.ne_zero]
    have := hr t h₁ h₂
    omega
  have hd : (weight z w 3 4).natDegree < 8 := by
    unfold weight
    refine lt_of_le_of_lt (natDegree_mul_le) ?_
    rw [natDegree_pow,natDegree_X_sub_C,natDegree_pow,natDegree_X_sub_C]
    decide
  obtain ⟨D,R,g,he,h₀⟩ := Probe.zero_poly zero hd
  have hg : Read P (vertical (weight z w 3 4)*Q) D (2*n) 30 (slice R (2*n-1)) :=
    ⟨R,g,rfl⟩
  obtain ⟨A,B,a,b,ha,hb,ea,eb,hdiv⟩ := hp.decompose hg he
  obtain ⟨ν,h₂⟩ := local_block h hw hne.symm
  rw [show weight z w 3 4 = weight w z 4 3 by rw [weight,weight,mul_comm]] at hb
  have hright : At 12 (expand K 3 b) 0 :=
    At.zero (h₂.read (by decide) hb eb).1 (by decide)
  obtain ⟨F,hF,hf⟩ := order_factor h.monic.ne_zero z
  rw [hz] at hF
  have hc := h.chart hz (by decide)
  have ht := tie hc
  have hform := ht.endForm hc .refl h.first h.second (h.centered z) hF
    (d := 1) (by decide) (by decide) (by decide)
  rw [weight,map_mul,mul_assoc,map_pow,map_sub,vertical_X,vertical_C] at ha
  obtain ⟨v,hv,htv⟩ := read_at ht hform.da (by decide) ha ea
  rw [border_vertical,eval_pow,eval_sub,eval_X,eval_C] at htv
  obtain ⟨a,b,t,d,e,he⟩ := Angle.representation hform hf
  obtain ⟨g,hg⟩ := rows hform hf he
  have hJ : (3:K)*J/1 ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) h.jn) one_ne_zero
  have hvn : v ≠ 0 := by
    rw [trace3 hform hf he g htv]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr hne)) hf)
      (hg.nonzero (by simpa using hJ)).2
  have hl : At 12 (expand K 3 (slice R (2*n-1))) v := by
    apply At.expand_congr _ hdiv (by decide)
    rw [map_add]
    simpa only [add_zero] using hv.add hright
  apply hvn
  rw [← hl.coeff,show 12 = 4*3 by decide,coeff_expand_mul (by decide : 0 < 3),slice_coeff,h₀]

end J2.ThreeNinetyEight
