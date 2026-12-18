module

public import J2.Twenty345.Reverse.Spring
public import J2.Residue.Common

/-! # Following one of the two branches for five steps -/

@[expose] public section
noncomputable section
namespace J2.Twenty345.Reverse
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

open Poles Minors Residue
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R B U V : Plane K} {J z w : K} {f A D : K[X]} {T : ℕ → Plane K}
    {i j n k d N : ℕ} {M : ℕ → K[X]} {I H : Fin 3 → ℕ} {c : ℤ}

namespace Tight

theorem step (h : Tight P Q B (k+1)) (ho : border B = X^20) :
    Tight (reindex (inward 1 1) (-20) 1 P) (zoom 1 1 Q)
      (reindex (inward 1 1) (-20) 1 B) k := by
  have hw : Bound (inward ↑(1:ℕ) ↑(1:ℕ)) P (-((↑(1:ℕ):ℤ)*↑(20:ℕ))) := by
    simpa using h.ordinary (by omega) ho
  obtain ⟨c,M,i,I,H,hc,hs,t,ha,hb,hi,he⟩ := h.witness
  obtain ⟨L,t',hL⟩ := t.zoom (by decide) ho (by decide : 0 < 1) (by decide : 0 < 1) hw
    (n := size k) (by unfold size; omega)
  obtain ⟨j,hj,hn⟩ := Minors.moved hL ha hb (by decide) he
  have hh := hs.change (by omega) (by omega : 1*20 ≤ 1*(20*(k+1))) hw
  have := Minors.gaps he
  simp only [Nat.cast_one,one_mul,Nat.cast_ofNat] at t' hh
  rw [show 20*(k+1)-20 = 20*k by omega] at hh
  exact ⟨by have := h.height;omega,_,_,j,I,H,by omega,hh,t',ha,hb,by omega,hn⟩

def follows (P : Plane K) (k : ℕ) (z : K) :=
  ∃ p : K[X], p.natDegree < k ∧ p.eval 0 = z ∧
    x K^(k*20) ∣ subst (x K) (x K^k*y K+along p) P

theorem follow (h : Tight P Q B (k+1)) (ho : border B = (X-C z)^20) :
    follows P (k+1) z := by
  induction k generalizing P Q B z with
  | zero =>
    have hw := (h.centered z).ordinary (by decide) (by
      rw [border_center,ho,pow_comp,sub_comp,X_comp,C_comp,add_sub_cancel_right])
    have hh := zoom_eq (a := 1) (b := 1) (m := 20) (P := center z P) (by simpa using hw)
    simp only [zoom,center,subst_subst,subst_x,subst_y,subst_C,map_add,pow_one] at hh
    exact ⟨C z,by simp,by simp,by rw [along_C,pow_one,hh]; exact dvd_mul_right ..⟩
  | succ k ih =>
    have hc := h.centered z
    have hb : border (center z B) = X^20 := by
      rw [border_center,ho,pow_comp,sub_comp,X_comp,C_comp,add_sub_cancel_right]
    have hw := hc.ordinary (by omega) hb
    have ht := hc.step hb
    obtain ⟨w,hw'⟩ := ht.root (by omega)
    obtain ⟨p,hp,_,T,he⟩ := ih ht hw'
    refine ⟨X*p+C z,natDegree_add_le .. |>.trans_lt ?_,by simp,T,?_⟩
    · have := natDegree_mul_le (p := (X : K[X])) (q := p)
      simp only [natDegree_X,natDegree_C] at *
      omega
    have hh := congrArg (subst (x K) (x K^(k+1)*y K+along p))
      (zoom_eq (a := 1) (b := 1) (m := 20) (P := center z P) (by simpa using hw))
    rw [map_mul,map_pow,subst_x] at hh
    norm_num only [Nat.cast_one,Nat.cast_ofNat] at hh
    rw [he] at hh
    simp only [zoom,center,subst_subst,subst_x,subst_y,subst_C,map_add,map_mul,pow_one] at hh
    rw [map_add,map_mul,along_X,along_C,Nat.succ_mul,pow_add _ ((k+1)*20) 20,
      mul_comm (x K^((k+1)*20)),mul_assoc,← hh]
    rw [pow_succ',mul_assoc,mul_add,add_assoc]

end Tight

end J2.Twenty345.Reverse
