module

public import J2.TwentyFold.Ceiling
public import J2.Moment.LinearWeight
public import J2.Residue.ReadZoom

/-! # Reading the five moments with prescribed factors at the light and heavy roots -/

@[expose] public section
noncomputable section
namespace J2.TwentyFold
open Polynomial Residue Hankel Minors

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V R : Plane K} {f g : K[X]} {z J a u : K} {i j m n : ℕ} {w : Weight}

variable {T : ℕ → Plane K} {b v : K}

def mark (z u : K) := y K-MvPolynomial.C z-MvPolynomial.C u*x K

def localize (z u : K) (P : Plane K) := subst (x K) (shiftY 1 u) (center z P)

def branchY (z u : K) := y K+MvPolynomial.C u*x K+MvPolynomial.C z

omit [CharZero K] [IsAlgClosed K] in
private theorem step (h : Hankel.Read P Q P 54 200 0) (g : Hankel.Read P (y K*Q) P 54 200 f) (z u : K) :
    Hankel.Read P (mark z u*Q) P 54 200 f := by
  have hx : Hankel.Read P (x K*Q) P 54 200 0 := by
    obtain ⟨R,hr,he⟩ := h
    obtain ⟨V,H,Z,D,hc,hp,hq⟩ := hr.data
    refine ⟨x K*R,⟨hr.monic,?_,V,x K*H,Z,x K*D,hc,hp,?_⟩,?_⟩
    · exact ((bound_x K (axis 1)).mul hr.low).mono (by simp [axis])
    · linear_combination x K*hq
    · rw [slice_x_mul,he,mul_zero]
  have hg := (g.add (h.scale (-z))).add (hx.scale (-u))
  rw [mul_zero,add_zero,mul_zero,add_zero] at hg
  convert hg using 2
  rw [mark,map_neg,map_neg]
  ring

omit [CharZero K] [IsAlgClosed K] in
theorem Moments.weighted (t : Moments P Q T) (m n : ℕ)
    (hz : ∀ l < m+n, forward T 54 l = 0) (z u : K) :
    Hankel.Read P (mark z u^m*(y K^n*Q)) P 54 200 (forward T 54 (m+n)) := by
  induction m generalizing n with
  | zero =>
    rw [pow_zero,one_mul,zero_add]
    exact ⟨_,(t n).forward 200,rfl⟩
  | succ m ih =>
    have h₀ := ih n (fun l hl => hz l (by omega))
    rw [hz (m+n) (by omega)] at h₀
    have h₁ := ih (n+1) (fun l hl => hz l (by omega))
    rw [pow_succ' (y K),mul_assoc,mul_left_comm (mark z u^m)] at h₁
    rw [pow_succ',mul_assoc,show m+1+n = m+(n+1) by omega]
    exact step h₀ h₁ _ _

omit [CharZero K] [IsAlgClosed K] in
theorem Split.column (h : Split P Q R f z J) :
    border P = (X-C z)^40*X^14 := by
  have hx : X^14 ∣ border P := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    rw [border_coeff]
    by_contra hn
    have hh := h.origin _ (MvPolynomial.mem_support_iff.mpr hn)
    rw [wt_inward,idx_left,idx_right] at hh
    omega
  have hz := pow_rootMultiplicity_dvd (border P) z
  rw [show (border P).rootMultiplicity z = 40 by rw [h.first,order_pow h.monic.ne_zero,h.order]] at hz
  have hc := coprime_linear (z := z) (v := X) (by simp [h.zn])
  have hm := ((monic_X_sub_C z).pow 40).mul (monic_X_pow 14)
  exact eq_of_monic_of_dvd_of_natDegree_le hm h.table.monic.border_monic
    (hc.pow.mul_dvd hz hx) (by
      rw [h.table.monic.border_degree,natDegree_mul ((monic_X_sub_C z).pow 40).ne_zero
        (monic_X_pow 14).ne_zero,natDegree_pow,natDegree_X_pow,natDegree_X_sub_C])

theorem Split.light (h : Split P Q R f z J)
    (hv : Value P (U*(y K^n*Q)) 14 200 i v)
    (hn : n ≤ 1) (hi : i ≤ 30+2*n) : v = 0 := by
  by_contra hne
  have hs : Source P Q 54 81 3 := h.source
  interval_cases n
  · rw [pow_zero,one_mul] at hv
    obtain ⟨B,S,hw,he,hr⟩ := hv
    have := hw.power_weight (by decide) he (by omega : i+2*54 < 200)
      (hr.trans_ne hne) (hs.multiple U) (by decide)
    omega
  rw [pow_one,mul_left_comm] at hv
  obtain ⟨B,S,hw,he,hr⟩ := hv
  have := Moment.Ratio.linear_weight hw (by decide) he (by omega : i+2*54 < 200)
    (hr.trans_ne hne) ((MomentOrder.ratio_of_source hs).multiply U)
    (by decide) (by decide : 0 < 2) (by decide : 0 < 1) (by decide) h.origin
  omega

theorem Split.value (h : Split P Q R f z J) (t : Moments P Q T)
    (hz : ∀ l < m+n, forward T 54 l = 0) (u : K) (hn : n ≤ 1) (hi : i ≤ 30+2*n) :
    Value (localize z u P) (y K^m*(branchY z u^n*localize z u Q)) 40 200 i
      ((forward T 54 (m+n)).coeff i) := by
  obtain ⟨W,hw,he⟩ := t.weighted m n hz z u
  have ha : AtIndex P (mark z u^m*(y K^n*Q)) (40+14) 200 i
      ((forward T 54 (m+n)).coeff i) := ⟨_,_,hw,by rw [← he,slice_coeff]⟩
  obtain ⟨b,c,hb,hc,hv⟩ := ha.split (by decide) (by decide) (by omega) one_ne_zero h.zn
    (by simp only [h.column,map_one,one_mul,map_zero,sub_zero])
  simp only [center,map_zero,add_zero,subst_id] at hc
  rw [hv,h.light hc hn hi,add_zero]
  have hs := hb.shift (by decide) (by decide : 0 < 1) u
  simpa [center,mark,shiftY,localize,branchY] using hs

end J2.TwentyFold
