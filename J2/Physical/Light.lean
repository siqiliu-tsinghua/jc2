module

public import J2.Physical.Derivative
public import J2.Approx.Other

/-! # The light branch controls every derivative along fixed physical parameter -/

@[expose] public section
noncomputable section
namespace J2.Physical
open Polynomial Residue Cluster

variable {K : Type*} [Field K] {P Q R A B T U V W : Plane K}
    {f g : Polynomial K} {a b d z J : K} {m n r k i j : ℕ}

open MvPolynomial

/-- Substitution along a light branch of width four. -/
structure Light (P U : Plane K) (m : ℕ) : Prop where
  unit : (border U).eval 0 ≠ 0
  speed : pderiv 1 U = x K^4
  order : x K^m ∣ subst (x K) U P

theorem shift_path {l E F : ℕ} (h : Shifts r n l k Q Q V W) (hs : Source Q P E F m) :
    ∃ T, border T = Polynomial.X ∧ pderiv 1 T = 1 ∧ Source V (subst (x K) T P) E F m := by
  induction h with
  | refl => exact ⟨y K,border_y,by simp [y],by rw [subst_id]; exact hs⟩
  | @push _ _ _ j c _ t _ _ _ ih =>
    obtain ⟨T,ht,hy,hj⟩ := ih
    refine ⟨subst (x K) (shiftY j c) T,(border_shear T t.ap c).trans ht,?_,?_⟩
    · rw [pderiv_subst,hy]
      simp [shiftY,x,y]
    · have hh := hj.shear j c
      rwa [subst_subst,subst_x] at hh

theorem light [CharZero K] [IsAlgClosed K] (hn : a ≠ 0)
    (hq : Starts (center a Q) 8)
    (hj : localJac 32 24 (center a Q) (center a P) = MvPolynomial.C J*x K^53)
    (hJ : J ≠ 0) : ∃ U, Light P U 24 := by
  obtain ⟨V,path,hs,hb⟩ := GD.light_lower (E := 32) (F := 24) (c := 3) hq
    (by decide) (by decide) hj hJ (by decide +kernel)
  have hu : Bound (inward ↑(4:ℕ) ↑(1:ℕ)) V (-((↑(4:ℕ):ℤ)*↑(8:ℕ))) :=
    weaken hb (by decide) (by decide)
  have hh : Source (center a Q) (center a P) 32 24 (3:ℕ) := ⟨J,hj⟩
  obtain ⟨T,ht,hy,hj'⟩ := shift_path path hh
  have hv := hj'.partner_bound (by decide : 4*8 = 32) (by decide) (by decide) (by decide) hs hu
  let U := zoom 4 1 T + MvPolynomial.C a
  refine ⟨U,?_,?_,?_⟩
  · have he (T : Plane K) : border (zoom 4 1 T) = Polynomial.C ((border T).eval 0) := by
      rw [zoom,pow_one]
      induction T using MvPolynomial.induction_on with
      | C c => simp
      | add _ _ ha hb => simp [ha,hb]
      | mul_X f i ih => fin_cases i <;> simp [x,y] at ih ⊢
    simp [U,he,ht,hn]
  · rw [show U = subst (x K^1) (x K^4*y K) T + MvPolynomial.C a from rfl,
      map_add,pderiv_C,pderiv_subst,hy]
    simp [x,y]
  have hd : x K^24 ∣ zoom 4 1 (subst (x K) T (center a P)) := by
    rw [zoom_eq (a := 4) (b := 1) (m := 24) hv]; exact dvd_mul_right _ _
  simpa only [U,center,zoom,subst_subst,subst_x,pow_one,subst_y,map_add,subst_C] using hd

namespace Light
variable (h : Light P U m)
include h

theorem differentiate {T : Plane K} (hl : n+4 ≤ k) (hd : x K^k ∣ subst (x K) U T) (d : K) :
    x K^n ∣ subst (x K) U (flow d T) := by
  have hu := GD.x_dvd_dy ((pow_dvd_pow (x K) hl).trans hd)
  rw [pderiv_subst,h.speed,show pderiv 1 (x K) = 0 by simp [x],mul_zero,zero_add,
    pow_add,mul_dvd_mul_iff_right (pow_ne_zero 4 (show x K ≠ 0 from X_ne_zero _))] at hu
  have hv := GD.x_dvd_euler ((pow_dvd_pow (x K) (by omega : n ≤ k)).trans hd)
  rw [pderiv_subst,show pderiv 0 (x K) = 1 by simp [x],mul_one,mul_add] at hv
  have hw := dvd_sub hv (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hu (pderiv 0 U)) (x K))
  rw [add_sub_cancel_right] at hw
  rw [flow,map_add,map_mul,map_mul,map_mul,subst_x]
  exact dvd_add (dvd_mul_of_dvd_right hw _) (dvd_mul_of_dvd_right hu _)

end Light

def strip (m r : ℕ) (d : K) (P : Plane K) (i : ℕ) :=
  lift m d (coeffX (chart m r d P) i)

theorem Frame.orders [CharZero K] (h : Frame m r d P) (hl : Light P U n)
    (hk : 4*k ≤ n) :
    x K^(n-4*k) ∣ subst (x K) U (moment r k (strip m r d P)) := by
  induction k with
  | zero =>
    have he : moment r 0 (strip m r d P) = y K^r*P := by
      simpa [moment,strip] using h.identity.symm
    rw [he,map_mul,mul_zero,Nat.sub_zero]
    exact dvd_mul_of_dvd_right hl.order _
  | succ k ih =>
    have hd := ih (by omega)
    have hf := hl.differentiate (n := n-4*(k+1)) (by omega) hd d
    rw [flow_moment (m := m) (T := strip m r d P) (fun i => flow_lift m d _) r k,map_sub,map_mul,map_mul] at hf
    have hg := dvd_sub (dvd_mul_of_dvd_right
      ((pow_dvd_pow _ (by omega : n-4*(k+1) ≤ n-4*k)).trans hd)
      (subst (x K) U ((m:Plane K)*rate d+((r:Plane K)-k)*y K))) hf
    rw [sub_sub_cancel] at hg
    apply x_pow_cancel _ hg
    rw [map_mul,subst_y,map_add,map_natCast,map_one,map_mul,map_add,map_natCast,map_one]
    exact mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero k)
      (fun hz => hl.unit (by rw [hz]; simp))

end J2.Physical
