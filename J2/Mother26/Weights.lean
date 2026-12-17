module

public import J2.Mother26.Transport
public import J2.Fourteen23.Probe

/-! # Five polynomial numerators for the two reverse directions

Write B and E for the sum and product of the two reverse centers. The
quadratic D has width one. The expression M is a polynomial quotient by D,
written without division so both width bounds also hold for a double center. -/

@[expose] public section
noncomputable section
namespace J2.Mother26.Test
open MvPolynomial Residue

variable {K : Type*} [Field K] (B E : K)

def D := (y K-1)^2 - C B*x K*(y K-1) + C E*x K^2
def U := D B E - x K
def L := U B E^2*(y K-1+D B E-C B*x K) - C E*x K^2*U B E
def R := (D B E-2*x K)*(y K-1-C B*x K) + U B E^2 - C E*x K^2
def M := x K^4 + (2*(y K-1)-C B*x K)*x K^2*R B E + D B E*R B E^2

def gamma := B-2*E
def eta := E^2-B*E+E

def weight (n p q : ℕ) := x K^n * U B E * L B E^p * M B E^q

private theorem expand_L :
    L B E = C E*x K^3 + x K^2*(y K-1-C B*x K) + D B E*R B E := by
  unfold L R U
  ring

theorem identity :
    D B E*M B E = L B E^2+C (gamma B E)*x K^3*L B E+C (eta B E)*x K^6 := by
  rw [expand_L,M,gamma,eta]
  simp only [map_sub,map_mul,map_ofNat,map_add,map_pow]
  unfold D
  ring

variable {B E} {b d : K} {n p q : ℕ}

private theorem quadratic (hb : B = 2*b+d) (he : E = b*(b+d)) :
    Rim 1 (tilt b (D B E)) d := by
  have hh : tilt b (D B E) = center (-1) (quadWeight d) := by
    simp only [D,tilt,shiftY,hb,he,quadWeight,center,map_add,map_sub,map_mul,map_ofNat,
      map_pow,map_one,subst_x,subst_y,subst_C,pow_one,map_neg]
    ring
  rw [hh]
  exact Fourteen23.shift_rim (Rim.quadratic d).2 _

private theorem widths (hb : B = 2*b+d) (he : E = b*(b+d)) :
    Rim 1 (tilt b (U B E)) d ∧ Rim 3 (tilt b (L B E)) d ∧ Rim 5 (tilt b (M B E)) d := by
  have hx : Rim 1 (x K) d := by simpa using Rim.x_power 1 d
  have hx' : tilt b (x K) = x K := subst_x _ _
  have hc (a : K) : tilt b (C a) = C a := subst_C _ _ _
  have hy : Rim 1 (tilt b (y K-1)) d := by
    have hv := Fourteen23.shift_rim (Rim.linear d).2 (-1)
    rw [tilt,map_sub,map_one,subst_y,shiftY,pow_one,add_sub_right_comm]
    simpa [center,sub_eq_add_neg] using hv.add (hx.C_mul b)
  have hD := quadratic hb he
  have hU : Rim 1 (tilt b (U B E)) d := by rw [U,map_sub,hx']; exact hD.sub hx
  have hR : Rim 2 (tilt b (R B E)) d := by
    rw [R,map_sub,map_add,map_mul,map_sub,map_mul,map_ofNat,hx',map_sub,map_mul,hc,
      map_pow,map_mul,hc,map_pow,hx']
    exact (((hD.sub (by simpa only [map_ofNat] using hx.C_mul 2)).mul (hy.sub (hx.C_mul B))).add
      (hU.power 2)).sub ((hx.power 2).C_mul E)
  refine ⟨hU,?_,?_⟩
  · rw [L,map_sub,map_mul,map_pow,map_sub,map_add,map_mul,hc,hx',map_mul,map_mul,hc,
      map_pow,hx']
    exact ((hU.power 2).mul ((hy.add hD).sub (hx.C_mul B))).sub (((hx.power 2).C_mul E).mul hU)
  rw [M,map_add,map_add,map_pow,hx',map_mul,map_mul,map_sub,map_mul,map_ofNat,map_mul,hc,
    hx',map_pow,hx',map_mul,map_pow]
  exact (((Rim.x_power 4 d).weaken (by decide : 4 ≤ 5)).add
    ((((show Rim 1 (2*tilt b (y K-1)) d by simpa only [map_ofNat] using hy.C_mul 2).sub (hx.C_mul B)).mul
      (hx.power 2)).mul hR)).add (hD.mul (hR.power 2))

theorem rim (hb : B = 2*b+d) (he : E = b*(b+d)) (hn : n+1+p*3+q*5 = 11) :
    Rim 11 (tilt b (weight B E n p q)) d := by
  obtain ⟨hu,hl,hm⟩ := widths hb he
  rw [weight,map_mul,map_mul,map_mul,map_pow,show tilt b (x K) = x K from subst_x _ _,
    map_pow,map_pow,← hn]
  exact (((Rim.x_power _ _).mul hu).mul (hl.power _)).mul (hm.power _)

private theorem at_zero (B E : K) :
    x K^5 ∣ zoom 5 2 (L B E) ∧ x K^10 ∣ zoom 5 2 (M B E) := by
  let H := (x K^5*y K-2-C B*x K^2)*y K
  have hd : zoom 5 2 (D B E) = 1+C B*x K^2+C E*x K^4+x K^5*H := by
    simp only [D,zoom,H,map_add,map_sub,map_pow,map_mul,map_one,subst_x,subst_y,subst_C]
    ring
  have hu : zoom 5 2 (U B E)-1 = x K*((C B-1)*x K+C E*x K^3+x K^4*H) := by
    rw [U,map_sub,hd,show zoom 5 2 (x K) = x K^2 from subst_x _ _]
    ring
  have hl : x K^5 ∣ zoom 5 2 (L B E) := by
    refine ⟨zoom 5 2 (U B E)^2*(y K+H)+C E*zoom 5 2 (U B E)*
      ((C B-1)*x K+C E*x K^3+x K^4*H),?_⟩
    rw [L,map_sub,map_mul,map_pow,map_sub,map_add,map_sub,map_one,hd,map_mul,map_mul,
      map_mul,map_pow,show zoom 5 2 (x K) = x K^2 from subst_x _ _,
      show zoom 5 2 (y K) = x K^5*y K from subst_y _ _,
      show zoom 5 2 (C B) = C B from subst_C _ _ _,
      show zoom 5 2 (C E) = C E from subst_C _ _ _]
    linear_combination C E*x K^4*zoom 5 2 (U B E)*hu
  refine ⟨hl,x_pow_cancel (P := zoom 5 2 (D B E)) (by simp [hd]) ?_⟩
  obtain ⟨T,ht⟩ := hl
  refine ⟨T^2+C (gamma B E)*x K*T+C (eta B E)*x K^2,?_⟩
  rw [← map_mul,identity,map_add,map_add,map_pow,map_mul,map_mul,map_mul,map_pow,map_pow,
    ht,show zoom 5 2 (x K) = x K^2 from subst_x _ _,
    show zoom 5 2 (C (gamma B E)) = C (gamma B E) from subst_C _ _ _,
    show zoom 5 2 (C (eta B E)) = C (eta B E) from subst_C _ _ _]
  ring

theorem origin (B E : K) (hn : 19 ≤ 2*n+5*p+10*q) :
    x K^19 ∣ zoom 5 2 (weight B E n p q) := by
  obtain ⟨⟨T,ht⟩,⟨V,hv⟩⟩ := at_zero B E
  apply (pow_dvd_pow (x K) hn).trans
  refine ⟨zoom 5 2 (U B E)*T^p*V^q,?_⟩
  rw [weight,map_mul,map_mul,map_mul,map_pow,map_pow,map_pow,ht,hv,
    show zoom 5 2 (x K) = x K^2 from subst_x _ _,pow_add,pow_add,pow_mul,pow_mul,pow_mul,
    mul_pow,mul_pow]
  ring

end J2.Mother26.Test
