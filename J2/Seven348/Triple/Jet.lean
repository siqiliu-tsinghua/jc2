module

public import J2.Seven348.Cleared.Local

/-! # Two Taylor coefficients at a simple pole -/

@[expose] public section
noncomputable section
namespace J2.Seven348.Triple
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] {P Q Z S : Plane K} {T M L D G H F U A B : K[X]}
    {a b c d j e g h z w u m J ε : K} {s : Finset K} {n i k : ℕ}

structure Jet (T : K[X]) (a b c : K) : Prop where
  left : T.coeff 0 = a
  middle : T.coeff 1 = b
  right : T.coeff 2 = c

theorem Jet.mul (p : Jet T a b c) (q : Jet M d j e) :
    Jet (T*M) (a*d) (a*j+b*d) (a*e+b*j+c*d) := by
  constructor <;> simp [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => T.coeff i*M.coeff j),
    Finset.sum_range_succ,p.left,p.middle,p.right,q.left,q.middle,q.right]

theorem Jet.tay (T : K[X]) (z : K) :
    Jet (taylor z T) (T.eval z) ((derivative T).eval z) ((taylor z T).coeff 2) :=
  ⟨taylor_coeff_zero ..,taylor_coeff_one ..,rfl⟩

theorem Jet.pow (p : Jet L ε (g*ε) (h*ε)) (n : ℕ) :
    Jet (L^n) (ε^n) (n*g*ε^n) ((n*h+(n.choose 2:K)*g^2)*ε^n) := by
  induction n with
  | zero => constructor <;> simp [coeff_one]
  | succ n ih =>
    rw [pow_succ]
    convert ih.mul p using 1 <;> push_cast <;> simp only [Nat.choose_succ_succ,Nat.choose_one_right,
      Nat.cast_add,pow_succ] <;> ring

structure Window (z : K) (T : K[X]) (ε g h : K) : Prop where
  root : T.eval z = 0
  simple : (derivative T).eval z = ε
  unit : ε ≠ 0
  slope : (taylor z T).coeff 2 = g*ε
  last : h*ε = 1
  cubic : T.Monic
  degree : T.natDegree = 3

theorem window (hs : s.card = 3) (hz : z ∈ s) :
    ∃ g h, Window z (nodes s) ((derivative (nodes s)).eval z) g h := by
  refine ⟨(taylor z (nodes s)).coeff 2 / (derivative (nodes s)).eval z,
    ((derivative (nodes s)).eval z)⁻¹,?_,rfl,nodes_simple hz,
    (div_mul_cancel₀ _ (nodes_simple hz)).symm,inv_mul_cancel₀ (nodes_simple hz),
    nodes_monic s,by rw [nodes_degree,hs]⟩
  rw [nodes_split hz]; simp

theorem Window.expand (p : Window z T ε g h) :
    ∃ L : K[X], taylor z T = X*L ∧ Jet L ε (g*ε) (h*ε) := by
  obtain ⟨L,hL⟩ := X_dvd_iff.mpr ((taylor_coeff_zero ..).trans p.root)
  have h₁ := (taylor_coeff_one z T).trans p.simple
  have h₂ := p.slope
  have h₃ : (taylor z T).coeff 3 = 1 := by
    rw [← p.degree,coeff_taylor_natDegree,p.cubic.leadingCoeff]
  rw [hL,coeff_X_mul] at h₁ h₂ h₃
  exact ⟨L,hL,h₁,h₂,h₃.trans p.last.symm⟩

theorem Window.row (p : Window z T ε g h) (he : C a*coeffX Z i = T^k*B) :
    a*entry (center z Z) i k = ε^k*B.eval z ∧
    a*entry (center z Z) i (k+1) = ε^k*((derivative B).eval z+k*g*B.eval z) ∧
    a*entry (center z Z) i (k+2) = ε^k*((taylor z B).coeff 2+k*g*(derivative B).eval z+
      (k*h+(k.choose 2:K)*g^2)*B.eval z) := by
  obtain ⟨L,hL,pL⟩ := p.expand
  have hw := ((pL.pow k).mul (Jet.tay B z))
  have hr (j : ℕ) :
      a*entry (center z Z) i (k+j) = (L^k*taylor z B).coeff j := by
    have hh := congrArg (taylor z) he
    rw [taylor_mul,taylor_C,taylor_mul,taylor_pow,hL,mul_pow,mul_assoc] at hh
    rw [← coeffX_coeff,coeffX_center,← taylor_apply,← coeff_C_mul,hh,add_comm,coeff_X_pow_mul]
  exact ⟨(hr 0).trans hw.left,(hr 1).trans (hw.middle.trans (by ring)),
    (hr 2).trans (hw.right.trans (by ring))⟩

end J2.Seven348.Triple
