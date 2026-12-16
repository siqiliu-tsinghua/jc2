module

public import J2.Octuple.Four
public import J2.Eightfold.Obstruction
public import J2.Minors.Weights
public import J2.Residue.ReadZoom

/-! # Contribution of an individual terminal eightfold root -/

@[expose] public section
noncomputable section
namespace J2.Octuple
open Polynomial Residue Poles Eightfold Minors Hankel

variable {K : Type*} [Field K] {P Q G D U : Plane K} {f g : K[X]}
    {j k l m n : ℕ} {J z w : K} {μ : ℕ → K}

/-- Principal coefficient after applying a weight that vanishes j times
at the center. The remaining weight only contributes its value at z. -/
theorem read_at (t : Tie (center z P) (center z Q) 2 3 8 1 3)
    (hd : (initialCol (center z P) 1 3 16).natDegree = 16) (hj : j ≤ 8)
    (h : Read P ((y K-MvPolynomial.C z)^j*(G*Q)) D 16 30 g)
    (he : border D = (X-C z)^16) :
    ∃ v, At (9+j) (expand K 3 g) v ∧
      Trace (initialCol (center z P) 1 3 16) (initialCol (center z Q) 1 3 24)
        ((border G).eval z) j v := by
  have h' := h.centered (by decide) z
  have es : center z (y K-MvPolynomial.C z) = y K := by
    rw [center,map_sub,subst_y,subst_C,add_sub_cancel_right]
  rw [map_mul,map_pow,es,map_mul] at h'
  obtain ⟨R,h',hr⟩ := h'
  have hD : border (center z D) = X^16 := by
    rw [border_center,he,pow_comp,sub_comp,X_comp,C_comp,add_sub_cancel_right]
  have hp := h'.zoom (by decide) hD (by decide : 0 < 1) (by decide : 0 < 3)
    t.first (l := (24+j)+1) (by omega)
  let W := zoom 1 3 (center z G) * (y K^j*Cluster.focus 1 3 24 (center z Q))
  have hq : zoom 1 3 (center z Q) = x K^24*Cluster.focus 1 3 24 (center z Q) := by
    have ht := t.second
    rw [← Nat.cast_mul] at ht
    exact zoom_eq ht
  have hw : zoom 1 3 (y K^j*(center z G*center z Q)) = x K^(24+j)*W := by
    rw [map_mul,map_pow,map_mul,hq,show zoom 1 3 (y K) = x K*y K by rw [zoom,subst_y,pow_one],
      mul_pow,pow_add]
    unfold W
    ring
  rw [hw] at hp
  obtain ⟨S,hs,hs'⟩ := hp.unpad
  refine ⟨entry S 0 15,⟨slice S 15,?_,?_⟩,?_⟩
  · apply mul_left_cancel₀ (pow_ne_zero 15 (X_ne_zero : (X : K[X]) ≠ 0))
    rw [← hr,show 16-1 = 15 by decide,← show 1*15 = 15 by decide,← slice_zoom,hs',
      slice_x_pow_mul,← mul_assoc,← pow_add,← add_assoc]
  · rw [← coeff_zero_eq_eval_zero,slice_coeff]
  · have hv : AtIndex (Cluster.focus 1 3 16 (center z P)) W 16 1 0 (entry S 0 15) :=
      ⟨_,_,hs,rfl⟩
    obtain ⟨T,ht,ht',hdiv⟩ := hv.read_zero (by decide) (by decide) hd
    refine ⟨T,ht,ht',?_⟩
    rw [show W = _ from rfl,map_mul,map_mul,map_pow,border_y,
      zoom_border (by decide : 0 < 1) (by decide : 0 < 3),border_center,eval_comp,eval_add,
      eval_X,eval_C,zero_add] at hdiv
    exact hdiv

def weight (z w : K) (j k : ℕ) := (X-C z)^j*(X-C w)^k

structure Local (P Q : Plane K) (z w : K) (μ : ℕ → K) : Prop where
  det : (four μ).det ≠ 0
  read : ∀ {j k : ℕ} {D : Plane K} {g : K[X]}, j ≤ 8 →
    Read P (vertical (weight z w j k)*Q) D 16 30 g → border D = (X-C z)^16 →
    X^(9+j) ∣ expand K 3 g ∧ (j ≤ 6 → k = 8 → At (9+j) (expand K 3 g) (μ j))

theorem local_block [CharZero K] [IsAlgClosed K] (h : Face 2 3 3 2 n P Q f J)
    (hz : f.rootMultiplicity z = 8) (hne : z ≠ w) : ∃ μ, Local P Q z w μ := by
  obtain ⟨F,hF,hn⟩ := order_factor h.monic.ne_zero z
  rw [hz] at hF
  have hc := h.chart hz (by decide)
  have ht := tie hc
  have hform := ht.endForm hc .refl h.first h.second (h.centered z) hF
    (d := 1) (by decide) (by decide) (by decide)
  have hJ : (3:K)*J/1 ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) h.jn) one_ne_zero
  obtain ⟨μ,hu⟩ := quartet hform hn (by simpa using hJ)
    (pow_ne_zero 8 (sub_ne_zero.mpr hne))
  refine ⟨μ,hu.nz,?_⟩
  intro j k D g hj hg he
  rw [weight,map_mul,mul_assoc,map_pow,map_sub,vertical_X,vertical_C] at hg
  obtain ⟨v,hv,hr⟩ := read_at ht hform.da hj hg he
  refine ⟨by obtain ⟨G,hg,_⟩ := hv; exact ⟨G,hg⟩,?_⟩
  intro hl hk
  subst k
  rw [border_vertical,eval_pow,eval_sub,eval_X,eval_C] at hr
  have ev : v = μ j := by
    refine hu.read _ hl _ ?_ hr
    intro he'
    rw [← hv.coeff,coeff_expand (by decide : 0 < 3),ite_eq_right (by omega)]
  rwa [← ev]

end J2.Octuple
