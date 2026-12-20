module

public import J2.Fourteen392.JetRead
public import J2.Fourteen392.Duet

/-! # 把两处局部方程写到同一坐标和首标下 -/

@[expose] public section
noncomputable section
namespace J2.Fourteen392
open Polynomial Residue Poles Cluster CommonRow
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q U V G W R H : Plane K} {f L A B : K[X]} {a b z w J v t : K} {i j k l n m : ℕ}


open ClockReduction
variable {u : Finset K}

open Orbit360
variable {E : Plane K} {F D N S M : K[X]} {c d s r η p e : K}

def AtRoot (A S : K[X]) (a z J t d : K) (u : ℕ → K) : Prop :=
  LinearJet z J t d (headAt A a).coeff (swing (headAt A a) (turnAt A S a)).coeff u

omit [CharZero K] [IsAlgClosed K] in
theorem headAt_const (A : K[X]) (a s : K) :
    headAt (C s*A) a = C s*headAt A a := by
  rw [headAt,mul_comp,C_comp,headAt]; ring

omit [CharZero K] [IsAlgClosed K] in
theorem turnAt_const (A S : K[X]) (a s η : K) :
    turnAt (C s*A) (C η*S) a = C (s*η)*turnAt A S a := by
  rw [turnAt,mul_comp,mul_comp,C_comp,C_comp,turnAt,map_mul]; ring

omit [CharZero K] [IsAlgClosed K] in
theorem swing_const (F D : K[X]) (s η : K) :
    swing (C s*F) (C η*D) = C (s^2*η)*swing F D := by
  rw [swing,swing,derivative_C_mul,derivative_C_mul,map_mul,map_pow]
  ring

omit [IsAlgClosed K] in
theorem Window.read (h : Window U A S J c a) (ha : a = 0 ∨ a = 1) (hJ : J ≠ 0) :
    ∃ η z : K, η ≠ 0 ∧
    let l := (A.eval a)⁻¹
    AtRoot (C l*A) (C η*S) a z (l^7*η^9*J) 1 (l^2*η^4*c)
      (fun n => l*η^3*entry U n 3) := by
  obtain ⟨E,G,hg,hp⟩ := h.rows
  have he := headAt_zero A ha
  obtain ⟨η,hη,z,p,e,hl⟩ := hg.normalize hJ (he ▸ h.unit)
  rw [he] at hl
  let l := (A.eval a)⁻¹
  have hf : (C l*headAt A a).coeff 0 = 1 := by
    rw [coeff_zero_eq_eval_zero,eval_mul,eval_C,he]
    exact inv_mul_cancel₀ h.unit
  have hj := Jet.law (hg.scale η l) hl hf
  have hw : (fun i => entry (dilate 1 η (l^3) E) i 1) =
      (swing (headAt (C l*A) a) (turnAt (C l*A) (C η*S) a)).coeff := by
    funext i
    rw [entry_dilate,hp,headAt_const,turnAt_const,swing_const,coeff_C_mul]
    ring
  have hu : (fun i => entry (dilate 1 η l U) i 3) = (fun n => l*η^3*entry U n 3) := by
    funext i
    rw [entry_dilate]
    ring
  have hc : l^12*η^4*(c*A.eval a^10) = l^2*η^4*c := by
    have := h.unit
    unfold l
    field_simp
  rw [hw,hu,hc,← headAt_const] at hj
  exact ⟨η,z,hη,hj⟩

end J2.Fourteen392
