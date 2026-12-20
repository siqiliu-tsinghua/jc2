module

public import J2.ThreeNinetyOne.Eleven.Tower

/-! # Degree cancellation in the transported second and third rows -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial Residue

variable {K : Type*} [Field K]
    {P Q R A B : Plane K} {J β δ z u v : K} {i j n m : ℕ}
    {f g a b p q t s : K[X]}

def grade (f : K[X]) (n : ℕ) (u : K) := f.natDegree ≤ n ∧ f.coeff n = u

namespace grade
theorem sub (h : grade f n u) (k : grade g n v) : grade (f-g) n (u-v) :=
  ⟨(natDegree_sub_le _ _).trans (max_le h.1 k.1),by rw [coeff_sub,h.2,k.2]⟩

theorem add (h : grade f n u) (k : grade g n v) : grade (f+g) n (u+v) :=
  ⟨(natDegree_add_le _ _).trans (max_le h.1 k.1),by rw [coeff_add,h.2,k.2]⟩

theorem next (h : grade f n u) : grade f (n+1) 0 :=
  ⟨h.1.trans (by omega),coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le h.1)⟩

theorem scale (h : grade f n u) (r : K) : grade (C r*f) n (r*u) :=
  ⟨(natDegree_C_mul_le _ _).trans h.1,by rw [coeff_C_mul,h.2]⟩

theorem shift (h : grade f n u) (i : ℕ) : grade (X^i*f) (n+i) u :=
  ⟨natDegree_mul_le.trans (by rw [natDegree_X_pow,add_comm n i]; exact Nat.add_le_add_left h.1 _),
    by rw [coeff_X_pow_mul,h.2]⟩

theorem radial (h : grade f n u) : grade (GD.radial f) n ((n:K)*u) :=
  ⟨(GD.radial_le _).trans h.1,by rw [GD.radial_coeff,h.2]⟩

theorem move (h : grade f n z) (E i : ℕ) (u v : K) :
    grade (drift E i u v f) (n+1) (v*(8*(n:K)+4*(i:K)-8*(E:K))*z) := by
  have hu := ((h.radial.scale 8).add (h.scale (5*(i:K)-8*(E:K)))).scale u
  have hv := ((h.radial.scale 8).add (h.scale (4*(i:K)-8*(E:K)))).scale v
  convert hu.next.add (hv.shift 1) using 1
  · simp only [drift,map_mul,map_sub,map_ofNat,map_natCast,pow_one]; ring
  ring
end grade

def corrected₂ (f a p : K[X]) (u v z : K) :=
  two 24 3 u v a p + C (2*z)*(X^2*(GD.radial f-20*f))

def corrected₃ (f a p t : K[X]) (u v z : K) :=
  three 24 2 u v a p t - C (48*u*z)*(X^2*f) -
    C (24*v*z)*(X^3*(GD.radial f-20*f))

theorem System.corrections (h : System f g a b p q t s β z J) (u v : K) :
    (corrected₂ f a p u v z).natDegree ≤ 23 ∧ (corrected₃ f a p t u v z).natDegree ≤ 24 := by
  have hf : grade f 22 (f.coeff 22) := ⟨h.df,rfl⟩
  have ha : grade a 23 0 := ⟨h.da,h.atop⟩
  have hp : grade p 24 (-2*z*f.coeff 22) := ⟨h.dp,h.ptop⟩
  have ht : grade t 25 0 := ⟨h.dt,h.ttop⟩
  have he := hf.radial.sub (hf.scale 20)
  have hu := ((hp.scale 2).sub (ha.move 24 3 u v)).add ((he.shift 2).scale (2*z))
  have hl := ((hp.scale 3).sub (ha.move 24 3 u v)).move 24 2 u v
  have hv := (((ht.scale 3).sub hl).sub ((hf.shift 2).scale (48*u*z)).next).sub
    ((he.shift 3).scale (24*v*z))
  norm_num [map_ofNat] at hu hv
  have h₁ : grade (corrected₂ f a p u v z) 24 0 := by
    convert hu using 1
    · norm_num [corrected₂,two,map_ofNat]
    ring
  have h₂ : grade (corrected₃ f a p t u v z) 25 0 := by
    convert hv using 1
    · norm_num [corrected₃,three,map_ofNat]
    ring
  exact ⟨Nat.le_of_lt_succ (GD.degree_drop h₁.1 h₁.2 (by decide)),
    Nat.le_of_lt_succ (GD.degree_drop h₂.1 h₂.2 (by decide))⟩

end J2.ThreeNinetyOne.Eleven
