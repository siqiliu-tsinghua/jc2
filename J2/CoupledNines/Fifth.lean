module

public import J2.CoupledNines.Alternative
public import J2.OneFortyFour.Five
public import J2.TwoNinetyFour.Fifth
public import J2.Poles.Angle

/-! # The exact fourth power of the contribution from the fivefold origin -/

@[expose] public section
noncomputable section
namespace J2.CoupledNines
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] {P Q H R T U V W : Plane K} {f g F G L S : K[X]}
    {u v w z a b c d p q x y t J : K} {i j k m n : ℕ}

variable [CharZero K] [IsAlgClosed K]

open OneFortyFour in
theorem read_five (h : Fractional P Q H) (g : Chart P Q 2 3 12 3 9)
    (ht : AtIndex (focus 5 4 18 P) (focus 5 4 27 Q) 18 75 2 w) :
    Value (center 0 (focus 5 4 18 P)) (center 0 (focus 5 4 27 Q)) 10 75 2 w := by
  obtain ⟨B,W,hp,rfl⟩ := ht
  have hn := h.split.col_ne h.tie.bp
  have hd := h.split.degree h.tie.bp
  have hm := GD.unit_monic hn
  have hd' := (GD.unit_degree hn).trans hd
  have ho := (GD.unit_order hn 0).trans h.root
  obtain ⟨a,ha,he⟩ := h.known
  have hb := hp.border_of_degree (by decide) (hm.pow 2) (by rw [natDegree_pow,hd']) ha he
  obtain ⟨f,U,V,v,hf,_,hf₀,_,hw,hu,hv,hs⟩ := hp.at_root hb hm hd' ho
    (by decide) (by decide) (by decide) (by decide : 2 < 75)
  have hz : entry V 2 (2*(9-5)-1) = 0 := by
    by_contra hh
    obtain ⟨z,k,A,D,hk,_,hk',ho',hw',ha',hv'⟩ := hw.local_pole
      (by decide) (by decide : 2 < 75) hh
    rw [hu,order_pow hf.ne_zero] at hk'
    have hz : z ≠ 0 := by
      intro hz
      rw [hz,rootMultiplicity_eq_zero (show ¬f.IsRoot 0 from hf₀)] at hk'
      omega
    change (initialCol P 5 4 18).rootMultiplicity z = k at ho'
    rw [he,rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr ha) (pow_ne_zero _ hm.ne_zero)),
      rootMultiplicity_C,order_pow hm.ne_zero,GD.unit_order hn] at ho'
    have hl := (h.split.column_gaps h.tie.coprime).mass hn hz
    rw [h.root,hd] at hl
    have hr : (col H).rootMultiplicity z = 1 := by omega
    have hc := g.child h.tie cut h.split z hr (by decide)
    rw [show k = 2 by omega] at hw' ha' hv'
    exact hv' (Poles.one_zero hc ⟨A,D,hw',ha',rfl⟩ (by decide))
  rw [hz,add_zero] at hs
  rw [hs]
  exact hv

theorem fifth (hj : J ≠ 0)
    (hp : border P = (C u*(X^5*(X^4+C d)))^2)
    (hq : border Q = (C u*(X^5*(X^4+C d)))^3)
    (hs : localJac 6 9 P Q = MvPolynomial.C (4*J)*J2.x K^8)
    (hc : Chart (center 0 P) (center 0 Q) 2 3 3 7 5)
    (hv : Value (center 0 P) (center 0 Q) 10 75 2 v) :
    4*v^4*(u*d) = -(2*J) := by
  have hh : localJac 6 9 (center 0 P) (center 0 Q) =
      MvPolynomial.C (4*J)*J2.x K^8 := by simpa [center] using hs
  have he : C u*(X^5*(X^4+C d)) = (X-C 0)^5*(C u*(X^4+C d)) := by
    rw [map_zero,sub_zero]; ring
  obtain ⟨A,B,R,h,hr,he',hdiv⟩ := hc.contribution hp hq hh (a := 1) (b := 3) (d := 4)
    (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) he hv
  norm_num at h
  apply TwoNinetyFour.amplitude _ (mul_ne_zero (by norm_num : (2:K) ≠ 0) hj) hr he' hdiv
  convert h using 1
  ring

end J2.CoupledNines
