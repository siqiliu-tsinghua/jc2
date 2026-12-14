module

public import J2.DoubleFour.Five
public import J2.DoubleFour.Six
public import J2.DoubleFour.Seven
public import J2.IntegralAxis.Translate

/-! # Eliminating the three centered four-moment systems -/

@[expose] public section
noncomputable section
namespace J2.DoubleFour
open Polynomial

variable {K : Type*} [Field K] {d : ℕ} {A M G H : Polynomial K} {c b : K}
variable [CharZero K]

theorem System.impossible (h : System d A M G c b) : False := by
  have ⟨_,_⟩ := h.range
  interval_cases d
  · exact h.exclude validFive
  · exact h.exclude validSix
  · exact h.exclude validSeven

theorem no_clock (hd : 5 ≤ d ∧ d ≤ 7) (ha : A.Monic) (hm : M.Monic) (hg : G.Monic)
    (da : A.natDegree = d-5) (dm : M.natDegree = 15-2*d) (dg : G.natDegree = d-3)
    (hb : b ≠ 0) (he : bracket (A^3*M+C c*G) M G = C b) : False := by
  obtain ⟨r,hr⟩ := IntegralAxis.kill_next (A := G) (n := d-4) (by omega)
  have h (F : Polynomial K) (hf : F.Monic) : (taylor r F).Monic :=
    (leadingCoeff_taylor _ _).trans hf
  apply System.impossible (d := d) (A := taylor r A) (M := taylor r M)
    (G := taylor r G) (c := c) (b := b)
  refine ⟨hd,h A ha,h M hm,h G hg,by rw [natDegree_taylor,da],by rw [natDegree_taylor,dm],
    by rw [natDegree_taylor,dg],hr,hb,?_⟩
  have hs (a : K) : taylorAlgHom r (C a) = C a := taylor_C r a
  have hc := congrArg (taylorAlgHom r) he
  simp only [bracket,map_sub,map_add,map_mul,map_pow,map_ofNat,hs,IntegralAxis.shift_derivative] at hc
  have ht (U : Polynomial K) : taylorAlgHom r U = taylor r U :=
    congrArg (fun L : K[X] →ₗ[K] K[X] => L U) (coe_taylorAlgHom r)
  simpa only [bracket,map_add,ht] using hc

end J2.DoubleFour
