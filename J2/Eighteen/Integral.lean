module

public import J2.Cluster.Normalized
public import J2.Seventeen.Moments
public import J2.Residue.ScaleZero

/-! # The sixth moment at a seventeenfold root inside the integral split -/

@[expose] public section
noncomputable section
namespace J2.Eighteen
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R U V B W : Plane K} {f g L : K[X]} {v w J z a b : K}
    {i j k m n l d c N : ℕ}
open GD

omit [IsAlgClosed K] in
theorem normalized {e r : ℕ} (h : Chart P Q 2 3 d c k)
    (t : Tie P Q 2 3 k i j) (u : Cut 2 3 d c k i j n e) (s : Split P Q H 2 3 k i j)
    (hv : AtIndex (focus i j (2*k) P) (focus i j (3*k) Q) (2*k) N r 0) :
    ∃ U V J, Face 2 3 n e k U V (unitLeading (col H)) J ∧ AtIndex U V (2*k) N r 0 := by
  obtain ⟨hm,hd,⟨α,hα,hp⟩,⟨β,hβ,hq⟩⟩ := s.normalized t
  obtain ⟨T,ht,_⟩ := h.clock t u s
  obtain ⟨J,hJ,hj⟩ := Cluster.source h t u
  have he := hv.scale_zero (inv_ne_zero hα) β⁻¹
  refine ⟨_,_,α⁻¹*β⁻¹*J,⟨by decide,by decide,by decide,u.dp,u.bound,hm,hd,
    ?_,?_,?_,mul_ne_zero (mul_ne_zero (inv_ne_zero hα) (inv_ne_zero hβ)) hJ,?_⟩,he⟩
  · let l := -(j:K)/2
    have hl : l ≠ 0 := ht.source
    have hc := unit_clock ht
    refine ⟨C l⁻¹*T,hc.pos,hc.den,hc.nz,one_ne_zero,?_⟩
    rw [derivative_mul,derivative_C]
    have hu : C l⁻¹*C l = 1 := by rw [← map_mul,inv_mul_cancel₀ hl,map_one]
    have hw := hc.eqn
    change _ = C l*_ at hw
    rw [map_one]
    linear_combination C l⁻¹*hw+unitLeading (col H)*hu
  · rw [map_mul,border_C,hp,← mul_assoc,← map_mul,inv_mul_cancel₀ hα,map_one,one_mul]
  · rw [map_mul,border_C,hq,← mul_assoc,← map_mul,inv_mul_cancel₀ hβ,map_one,one_mul]
  rw [localJac_scale,hj,← mul_assoc,← map_mul]

theorem seventeen (h : Face 2 3 6 2 18 P Q f J) (hz : f.rootMultiplicity z = 17)
    (hv : AtIndex P Q 36 100 6 0) : False := by
  have g := h.translate z
  have he : (f.comp (X+C z)).rootMultiplicity 0 = 17 := by
    rw [order_comp h.monic.ne_zero (by simp),eval_add,eval_X,eval_C,zero_add,hz]
  have hm : Seventeen.Marked 18 (center z P) (center z Q) (f.comp (X+C z)) J := by
    refine ⟨g,he,fun w hw => ?_,by decide⟩
    obtain ⟨D,hD,hn⟩ := order_factor g.monic.ne_zero 0
    rw [he,map_zero,sub_zero] at hD
    have hd : D ≠ 0 := fun h => hn (by simp [h])
    have ht := g.degree
    rw [hD,natDegree_mul (pow_ne_zero _ X_ne_zero) hd,natDegree_X_pow] at ht
    rw [hD,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) hd),
      rootMultiplicity_eq_zero (by simp [IsRoot,hw]),zero_add]
    exact (order_le_degree D w).trans (by omega)
  obtain ⟨f',g',s,a⟩ := hm.site
  obtain ⟨B,R,hr,heq⟩ := hv
  have hb := hr.border_of_degree (by decide) (h.monic.pow 2)
    (by rw [natDegree_pow,h.degree]) one_ne_zero (by rw [map_one,one_mul,h.first])
  have hh : border B = border P := hb.trans h.first.symm
  have hc : Value (center z P) (y K^0*center z Q) 34 100 6 0 := by
    have hr' : Piece (center z P) (y K^0*center z Q) (center z B) (center z R) 36 100 := by
      rw [pow_zero,one_mul]
      exact hr.shift _
    have ha := hm.value (j := 0) (i := 6) hr' (by rw [border_center,hh,border_center]) (by decide)
    rwa [show entry (center z R) 6 (2*18-1) = 0 from
      (shift_entry hr.low (by decide) z 6).trans heq] at ha
  exact mul_ne_zero a.term.unit a.jet.sixth (a.diagonal hc le_rfl (by decide) rfl).symm

theorem integral (h : Chart P Q 2 3 24 3 18) (t : Tie P Q 2 3 18 1 1)
    (u : Cut 2 3 24 3 18 1 1 6 2) (s : Split P Q H 2 3 18 1 1)
    (hz : (col H).rootMultiplicity z = 17) (hv : Value P Q 36 300 25 0) : False := by
  obtain ⟨U,V,J,g,hg⟩ := normalized h t u s (r := 6) (N := 100)
    (hv.next (by decide) t.ap t.bp t.first t.second (by decide) (by decide))
  exact seventeen g ((unit_order (s.col_ne t.bp) _).trans hz) hg

end J2.Eighteen
