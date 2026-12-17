module

public import J2.TwinTwelve.Frame
public import J2.Sixfold.Last.Regular

/-! # The quadratic chart followed by the reciprocal coordinate at the finite axis -/

@[expose] public section
noncomputable section
namespace J2.TwinTwelve
open MvPolynomial Residue Cover OneForty TwoRoots Sixfold Sixfold.Last

variable {K : Type*} [Field K] {P Q H F G S U V L : Plane K} {a b c d u t r z J : K}
    {f : Polynomial K} {m n e k i j R : ℕ}

abbrev sectionAt (a t u : K) (m : ℕ) (P : Plane K) := change a t u (back 2 m P)

def rw₃ := mixed (-1) (-3)
def reverse₃ (m : ℕ) (P : Plane K) := reindex rw₃ (↑(3*m:ℕ)) 0 P
def adjust₃ (t c d : K) := y K-C t*x K^3+C c*x K^2+C d*x K
def bend (t c d : K) (m : ℕ) (P : Plane K) :=
  subst (x K) (adjust₃ t c d) (reverse₃ m P)
def readBack (t c d : K) (m : ℕ) (P : Plane K) :=
  reindex (dir 1 0) (↑(3*m:ℕ)) 1 (bend t c d m P)

theorem cyclic (h : TwentyEightEnd.Side 7 2 m b P) : Cyclic P 2 m := by
  refine ⟨?_,?_⟩
  · intro v hv
    have hs := h.grid v hv
    rw [Nat.ModEq]
    norm_num at hs
    omega
  have hh := h.top
  rw [show dir 1 1 = ordinary by funext j; simp [dir,ordinary]] at hh
  simpa [Level,ordinary] using hh

theorem regular (h : TwentyEightEnd.Side 7 2 m b P) : RegularAt P m (-b) 0 := by
  simpa only [RegularAt,adjust,map_zero,zero_mul,add_zero] using! h.low

theorem high₃ (h : Bound (axis 0) P m) : Bound rw₃ P (↑(3*m:ℕ)) := by
  intro v hv
  have hh := h v hv
  rw [wt_axis] at hh
  rw [rw₃,wt_mixed]
  omega

theorem at_reverse {E : Type*} [Field E] (h : Bound (axis 0) P m) (f : K →+* E) {A : E} (ha : A ≠ 0) (B : E) :
    atPair f A B (reverse₃ m P) = A^(3*m) * atPair f ((A^3)⁻¹*B) A P := by
  rw [reverse₃,P.as_sum,map_sum,map_sum,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v hm
  have he : A^(↑(3*m:ℕ)-wt rw₃ v).toNat = A^(3*m)*(((A^3)⁻¹)^(v 0)*A^(v 1)) := by
    rw [← zpow_natCast,Int.toNat_of_nonneg (sub_nonneg.mpr (high₃ h v hm)),
      ← zpow_natCast _ (v 0),← zpow_natCast _ (v 1),← zpow_natCast _ 3,← zpow_neg,
      ← zpow_mul,← zpow_natCast _ (3*m),← zpow_add₀ ha,← zpow_add₀ ha]
    congr 1
    rw [rw₃,wt_mixed]
    ring
  rw [reindex_term,monomial_pair,map_mul,map_mul,map_pow,map_pow,at_C,at_x,at_y,
    map_mul,map_mul,map_pow,map_pow,at_C,at_x,at_y,mul_pow,he]
  ring

open Sixfold.Last.Test

theorem argument (h : Test 1 a t u c d r U V L) :
    ((axisT U)^3)⁻¹ *
    atPair (base K) (axisT U) (embed K V)
      (adjust₃ t c (tail a t u c d)) = axisZ L t := by
  have hu := (map_ne_zero_iff _ (inj K)).mpr h.un
  have hx := sx_ne K
  have hw := congrArg (embed K) h.width
  simp only [map_mul,map_pow,map_sub,pow_one] at hw
  simp only [adjust₃,map_add,map_sub,map_mul,map_pow,at_x,at_y,at_C,axisT,axisZ,base,
    RingHom.comp_apply]
  field_simp
  linear_combination embed K (x K)^2 * hw

theorem regular_bound (h : TwentyEightEnd.Side 7 2 e b P)
    (hp : Bound (axis 0) (sectionAt a t u e P) m) :
    Bound (dir 1 0) (bend t (-b) (tail a t u (-b) 0) m (sectionAt a t u e P)) (↑(3*m:ℕ)) := by
  obtain ⟨r,U,V,L,hs⟩ := prepare a t u (-b) 0 1
  obtain ⟨S,hS⟩ := hs.out_eval (cyclic h) (regular h)
  have hu : axisT U ≠ 0 := mul_ne_zero (inv_ne_zero (pow_ne_zero _ (sx_ne K)))
    ((map_ne_zero_iff _ (inj K)).mpr hs.un)
  have hh : readAt (dir 2 0) (bend t (-b) (tail a t u (-b) 0) m (sectionAt a t u e P)) U V =
      embed K (x K)^(-(↑(6*m:ℕ):ℤ))*embed K (U^(3*m)*S) := by
    rw [readAt,dir_zero,dir_one,neg_zero,zpow_zero,one_mul,zpow_neg,
      show (2:ℤ) = ↑(2:ℕ) by rfl,zpow_natCast,bend,at_subst,at_x,
      at_reverse hp _ hu,argument hs,hS,map_mul,map_pow,zpow_neg,zpow_natCast,axisT,mul_pow,
      inv_pow,← pow_mul,show 2*(3*m) = 6*m by omega,mul_assoc]
  have hb := probe_bound (by decide : dir 2 0 0 ≠ 0) (one_ne_zero : (1:K) ≠ 0) one_ne_zero
    (by rw [hs.unit,map_one]) (by rw [hs.linear,map_one,one_mul]) hh
  intro v hv
  have ht := hb _ hv
  rw [wt_dir] at ht ⊢
  omega

theorem section_source [CharZero K] (h : Frame P Q f a b J) (t u : K) :
    jac (sectionAt a t u 56 P) (sectionAt a t u 84 Q) = C (-J/(2:ℕ))*offset a u := by
  have hh := (cyclic h.left).source (cyclic h.right) (by decide) h.face.equation (j := 1) rfl
  have hc : jac (x K+C t) (offset a u) = 1 := by simp [jac,offset,x,y]
  rw [sectionAt,sectionAt,change,jac_subst,hc,mul_one,hh,pow_one,map_mul,subst_C,subst_y]

end J2.TwinTwelve
