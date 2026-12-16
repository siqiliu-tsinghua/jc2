module

public import J2.FourClusters.Remainder
public import J2.GD.Jet.Agree
public import J2.Residue.Linear
public import J2.Residue.ReadZoom

/-! # The terminal derivative, residue and value of the larger output -/

@[expose] public section
noncomputable section
namespace J2.FourClusters
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K]
    {P Q H R U V T W G A B D E : Plane K} {J u v w p q z a b l c : K}
    {f g L M : K[X]} {m n i j k N : ℕ}

variable {d e r s t : K}


open GD (Agree)

/-- The lower variable in the unramified chart is the fourth power of the
terminal parameter. Only the integral exponents contribute to the trace. -/
def down (P : Plane K) (j : ℕ) := contract 4 (slice P j)

theorem down_coeff (P : Plane K) (j i : ℕ) : (down P j).coeff i = entry P (4*i) j := by
  rw [down,coeff_contract (by decide : 4 ≠ 0),mul_comm i,slice_coeff]

theorem down_zero (P : Plane K) (j : ℕ) :
    (down P j).eval 0 = (border P).coeff j := by
  rw [← coeff_zero_eq_eval_zero,down_coeff,mul_zero,border_coeff]; rfl

structure Scale (f : K[X]) (a c : K) : Prop where
  first : f.coeff 1 = a*f.coeff 0
  second : 2*f.coeff 2 = a*f.coeff 1+c*f.coeff 0

theorem Motion.scale (h : Motion P a b c d) (i : ℕ) :
    Scale (down P i) (a+b*i) (c+d*i) := by
  have h₁ := congrArg (fun f : K[X] => f.coeff i) h.first
  have h₂ := congrArg (fun f : K[X] => f.coeff i) h.second
  simp only [fourth,eighth,coeff_sub,coeff_ofNat_mul,act_coeff,coeff_zero,coeffX_coeff,
    border_coeff] at h₁ h₂
  constructor
  · simp only [down_coeff]
    exact sub_eq_zero.mp h₁
  simp only [down_coeff]
  exact sub_eq_iff_eq_add'.mp (sub_eq_zero.mp h₂)

theorem Scale.mul (hf : Scale f a b) (hg : Scale g c d) :
    Scale (f*g) (a+c) (b+d) := by
  constructor
  · norm_num [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => f.coeff i*g.coeff j),Finset.sum_range_succ]
    linear_combination g.coeff 0*hf.first+f.coeff 0*hg.first
  norm_num [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => f.coeff i*g.coeff j),Finset.sum_range_succ]
  linear_combination g.coeff 0*hf.second+f.coeff 0*hg.second+
    g.coeff 1*hf.first+f.coeff 1*hg.first

theorem Scale.align [CharZero K] (hf : Scale f a b) (hg : Scale g a b) :
    Agree 3 (C (g.eval 0)*f) (C (f.eval 0)*g) := by
  apply GD.Agree.of_coeff
  intro i hi
  rw [coeff_C_mul,coeff_C_mul,← coeff_zero_eq_eval_zero,← coeff_zero_eq_eval_zero]
  interval_cases i
  · ring
  · rw [hf.first,hg.first]; ring
  have he : g.coeff 0*f.coeff 1 = f.coeff 0*g.coeff 1 := by rw [hf.first,hg.first]; ring
  linear_combination (g.coeff 0*hf.second-f.coeff 0*hg.second+a*he)/2

theorem Corner.restore [CharZero K] (h : Corner A (corrected A B p) u J) :
    Agree 3 (down (corrected A B p) 0) (down B 0) := by
  apply GD.Agree.of_coeff
  intro i hi
  rw [down_coeff,down_coeff,corrected,entry_sub,sub_eq_self]
  interval_cases i
  · exact entry_x_pow_mul (by decide) _ _
  · rw [show 4*1 = 1+3 by decide,entry_pad,entry_scale,← coeffX_coeff,h.quiet.1 1 (by decide) (by decide) (by decide),coeff_zero,mul_zero]
  rw [show 4*2 = 5+3 by decide,entry_pad,entry_scale,← coeffX_coeff,h.quiet.1 5 (by decide) (by decide) (by decide),coeff_zero,mul_zero]

theorem corrected_piece (h : Piece A B U R 9 N) (p : K) :
    Piece A (corrected A B p) U R 9 N := by
  rw [corrected,show x K^3*(MvPolynomial.C p*A) = A*(x K^3*MvPolynomial.C p) by ring]
  exact h.sub_multiple _

variable [CharZero K]

theorem Corner.response (h : Corner A (corrected A B p) u J) (ht : Piece A B U R 9 N)
    (hn : 9 ≤ N) :
    Agree 3 (C ((down B 0).eval 0)*(down A 1*down R 8))
      (C ((down A 1).eval 0*(down R 8).eval 0)*down B 0) := by
  obtain ⟨a,b,c,d,ha,hb⟩ := h.motion
  have hr := transfer ha hb (corrected_piece ht p) hn h.form.da
  have hm : Scale (down A 1*down R 8) (4*a+b*(↑(0:ℕ):K)) (4*c+d*(↑(0:ℕ):K)) := by
    convert (ha.scale 1).mul (hr.scale 8) using 1 <;> push_cast <;> ring
  have he := hm.align (hb.scale 0)
  rw [down_zero (corrected A B p),corrected_border,← down_zero,eval_mul] at he
  exact he.trans ((GD.Agree.refl _).mul h.restore)

structure Amplitude (J v w D : K) : Prop where
  ne : v ≠ 0
  jac : w*D = -J
  quad : 135*(D^2)^2+216*D^2*(v*J)+80*(v*J)^2 = 0

theorem Corner.amplitude (h : Corner A (corrected A B p) u J) (ht : Piece A B U R 9 N)
    (hn : 0 < N) :
    Amplitude J ((down R 8).eval 0) ((down A 1).eval 0) ((down B 0).eval 0) := by
  have hv : AtIndex A (corrected A B p) 9 N 0 ((down R 8).eval 0) :=
    ⟨_,_,corrected_piece ht p,by rw [down_zero,border_coeff]; rfl⟩
  obtain ⟨L,hL,hv',hd⟩ := hv.read_zero hn (by decide) h.form.da
  have hh := (Triple.presentation h.form h.un hL hv' hd).1
  rw [down_zero,down_zero,down_zero]
  rw [corrected_border,down_zero] at hh
  generalize (border A).coeff 1 = w at *
  generalize (border B).coeff 0 = D at *
  generalize (border R).coeff 8 = v at *
  have h₁ : w*D = -J := by linear_combination w*hh.b₀+hh.source
  refine ⟨hh.law.ne h.jn,h₁,?_⟩
  rw [← neg_eq_iff_eq_neg.mpr h₁]
  have hf : 135*D^2-216*D*v*w+80*v^2*w^2 = 0 := by
    linear_combination (135*D-36*v*w-180*v^3*u)*hh.b₀+16*v^2*hh.quad
  linear_combination D^2*hf

end J2.FourClusters
