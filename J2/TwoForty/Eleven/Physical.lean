module

public import J2.TwoForty.Eleven.Division
public import J2.TwoForty.Eleven.Input
public import J2.Quintic.Shift

/-! # Multiplication and finite division in the weighted angular rows -/

@[expose] public section
noncomputable section
namespace J2.TwoForty.AtEleven
open Polynomial Residue

variable {K : Type*} [Field K] {P Q A B : Plane K} {b t κ a d e c u v : K}
    {m n i j k r : ℕ} {f g S T W U : Polynomial K}


def lead (d a : K) (m : ℕ) (f : Polynomial K) : Seq K :=
  (Good.dilate d (reflect m (C a*f))).coeff

theorem lead_eq (d a : K) (f : Polynomial K) (hi : i ≤ m) :
    lead d a m f i = a*f.coeff (m-i)*d^i := by
  rw [lead,Good.coeff_dilate,coeff_reflect,revAt_le hi,coeff_C_mul]

theorem lead_zero (d a : K) (hf : f.natDegree ≤ m) (hi : m < i) :
    lead d a m f i = 0 := by
  rw [lead,Good.coeff_dilate,coeff_reflect,revAt_eq_self_of_lt hi,coeff_C_mul,
    coeff_eq_zero_of_natDegree_lt (hf.trans_lt hi),mul_zero,zero_mul]

theorem lead_mul (d a b : K) (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n) (i : ℕ) :
    lead d (a*b) (m+n) (f*g) i = conv (lead d a m f) (lead d b n g) i := by
  rw [lead,map_mul,mul_mul_mul_comm,reflect_mul _ _ ((natDegree_C_mul_le ..).trans hf)
    ((natDegree_C_mul_le ..).trans hg),map_mul,coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun u v => lead d a m f u*lead d b n g v) i

theorem lead_plane (hp : Bound (axis 1) P m) (hq : Bound (axis 1) Q n) (i j : ℕ) (d a b : K) :
    lead d (a*b) (m+n) (coeffX (P*Q) j) i =
    ∑ l ∈ Finset.range (j+1), conv (lead d a m (coeffX P l)) (lead d b n (coeffX Q (j-l))) i := by
  simp only [← lead_mul d a b (hp.horizontal_degree _) (hq.horizontal_degree _)]
  simp only [lead,Good.coeff_dilate,coeff_reflect,coeff_C_mul,coeffX_mul]
  simp only [← lcoeff_apply,map_sum,Finset.mul_sum,Finset.sum_mul]

def physical (d a t : K) (m : ℕ) (P : Plane K) : Four K where
  a := lead d a m (coeffX P 0)
  b := fun i => t⁻¹*lead d a m (coeffX P 1) i
  c := fun i => 10*t⁻¹^2*lead d a m (coeffX P 2) i
  d := fun i => 120*t⁻¹^3*lead d a m (coeffX P 3) i

theorem conv_scale (a b : K) (f g : Seq K) (i : ℕ) :
    conv (fun j => a*f j) (fun j => b*g j) i = a*b*conv f g i := by
  rw [conv,conv,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem conv_left (a : K) (f g : Seq K) (i : ℕ) :
    conv (fun j => a*f j) g i = a*conv f g i := by simpa using conv_scale a 1 f g i

theorem conv_right (b : K) (f g : Seq K) (i : ℕ) :
    conv f (fun j => b*g j) i = b*conv f g i := by simpa using conv_scale 1 b f g i

theorem physical_product (hp : Bound (axis 1) P m) (hq : Bound (axis 1) Q n) (d a b t : K) :
    physical d (a*b) t (m+n) (P*Q) = times 1 (physical d a t m P) (physical d b t n Q) := by
  simp only [physical,times]
  congr 1 <;> ext i <;> simp only [lead_plane hp hq,Finset.sum_range_succ,
    Finset.sum_range_zero,Nat.reduceSub,conv_left,conv_right] <;> ring

theorem physical_low (h : Low (y K*Q-P) m) (hm : 0 < m) (he : n+1 = m+k) (d a t : K) :
    EqualAt k (physical d a t (n+1) P) (physical d a t n Q) := by
  have hh (i j : ℕ) (hi : i ≤ k) :
      lead d a (n+1) (coeffX P j) i = lead d a n (coeffX Q j) i := by
    rw [lead_eq _ _ _ (by omega),lead_eq _ _ _ (by omega)]
    have hz := low_iff.mp h (n+1-i) (by omega)
    have hv := congrArg (fun f => Polynomial.coeff f j) hz
    rw [slice_sub,coeff_sub,coeff_zero,sub_eq_zero,slice_coeff,slice_coeff,← coeffX_coeff,
      ← coeffX_coeff,← vertical_X,coeffX_vertical_mul,show n+1-i = n-i+1 by omega,
      coeff_X_mul] at hv
    rw [show n+1-i = n-i+1 by omega,hv]
  unfold EqualAt
  simp only [physical]
  refine ⟨fun i hi => hh i 0 hi,?_,?_,?_⟩ <;> intro i hi <;> rw [hh _ _ hi]

omit [Field K] in
theorem EqualAt.restrict {P Q : Four K} (h : EqualAt n P Q) (hm : m ≤ n) : EqualAt m P Q :=
  ⟨fun i hi => h.1 i (hi.trans hm),fun i hi => h.2.1 i (hi.trans hm),
    fun i hi => h.2.2.1 i (hi.trans hm),fun i hi => h.2.2.2 i (hi.trans hm)⟩

omit [Field K] in
theorem EqualAt.refl (m : ℕ) (p : Four K) : EqualAt m p p :=
  ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩

theorem read_zero (h : Input P Q A B b t κ) (d : K) {f g : Seq K} {p : Params K}
    (hs : p.s = 1)
    (hf : EqualAt 7 (series 3 f p) (physical d (b⁻¹^3) t 9 P))
    (hg : EqualAt 7 (series 4 g p) (physical d (b⁻¹^4) t 12 Q)) :
    read f g p = (0,0,0) := by
  have hp : (series 3 f p).a 0 = 1 := by
    rw [hf.1 0 (by decide)]
    simp only [physical,coeffX_zero,lead_eq _ _ _ (by decide : 0 ≤ 9),Nat.sub_zero,
      pow_zero,mul_one,h.lead,← mul_pow,inv_mul_cancel₀ h.bn,one_pow]
  have hq : (series 4 g p).a 0 = 1 := by
    rw [hg.1 0 (by decide)]
    simp only [physical,coeffX_zero,lead_eq _ _ _ (by decide : 0 ≤ 12),Nat.sub_zero,
      pow_zero,mul_one,h.leadQ,← mul_pow,inv_mul_cancel₀ h.bn,one_pow]
  have ha : EqualAt 4 (quotient 1 (series 3 f p) (series 4 g p)) (physical d b⁻¹ t 4 A) := by
    apply quotient_ok hp
    refine ((hf.restrict (by decide : 4 ≤ 7)).times (.refl _ _)).trans
      (EqualAt.trans ?_ (hg.restrict (by decide)).symm)
    rw [← physical_product h.left h.a,← pow_succ]
    exact physical_low (n := 12) (k := 4) h.first (by decide) rfl d (b⁻¹^4) t
  have hb : EqualAt 7 (quotient 1 (series 4 g p) (times 1 (series 3 f p) (series 3 f p)))
      (physical d (b⁻¹^2) t 7 B) := by
    apply quotient_ok hq
    refine (hg.times (.refl _ _)).trans (EqualAt.trans ?_ (hf.times hf).symm)
    rw [← physical_product h.right h.bnd,← physical_product h.left h.left,← pow_add,← pow_add]
    exact physical_low (n := 18) (k := 7) h.second (by decide) rfl d (b⁻¹^6) t
  simp only [read,hs,Prod.mk.injEq]
  rw [ha.2.2.1 4 le_rfl,ha.2.2.2 4 le_rfl,hb.2.2.2 7 le_rfl]
  simp only [physical,lead_eq _ _ _ (le_refl 4),lead_eq _ _ _ (le_refl 7),Nat.sub_self,
    coeffX_coeff,h.m₁,h.m₂,h.m₃,mul_zero,zero_mul,and_self]

end J2.TwoForty.AtEleven
