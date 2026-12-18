module

public import J2.Eleven372.Corner
public import J2.Eleven372.Variation

/-! # Physical values of the unweighted and weighted residues -/

@[expose] public section
noncomputable section
namespace J2.Eleven372
open Polynomial Poles Residue
open scoped Classical

open IsLocalRing Good TwoTwentyEight TwoForty

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R H T U V W : Plane K} {z w a b J u L v t : K} {f g M F A B G : K[X]}
    {i j k d n : ℕ}

structure Local (P Q : Plane K) (f g : K[X]) (J : K) : Prop extends
    Poles.Face 3 4 3 2 24 P Q f J where
  root : f.rootMultiplicity 0 = 11
  factor : f = X^11*g
  unit : g.eval 0 ≠ 0

namespace Local
variable (h : Local P Q f g J) (D : ValuationSubring K) [CharP (ResidueField D) 19]
include h

theorem tie : Tie P Q 3 4 11 1 4 := ElevenFace.tie h.toFace h.root

theorem form : EndForm 3 4 11 4 (border (stretch 33 P)) (border (stretch 44 Q))
    (g.eval 0) (4*J) := ElevenFace.form h.toFace h.root h.factor

theorem third (hv : Value P Q 33 40 3 v) :
    ∃ m : ResidueField D, (m = 3 ∨ m = -1) ∧
      Red D (v^19*(g.eval 0)^2/(J/19)^3) m := by
  obtain ⟨u,w,hu,_,hm⟩ := marks D h.form h.unit h.jn
  obtain ⟨R,hr,hR,hd⟩ := hv.leading (by decide) (by decide : 0 < 1) (by decide : 0 < 4)
    h.tie.first (n := 44) h.tie.second (by decide) (by decide) h.form.da
  have ha := h.form.da
  have hz : Amplitude (border (stretch 33 P)) (border (stretch 44 Q)) v := by
    refine ⟨R,?_,?_,hd⟩
    · rw [ha]
      by_cases hn : R = 0
      · rw [hn,natDegree_zero];decide
      exact (natDegree_lt_iff_degree_lt hn).mpr hr
    rw [← coeff_natDegree,ha]
    exact hR
  rw [hz.unique hu]
  exact hm.third

theorem fourth {s : K} (hv : Value P (y K^3*(y K+MvPolynomial.C s)^3*Q) 33 40 4 v) :
    ∃ w : K, Red D (w^19*(g.eval 0)^9/(J/19)^4) (-3) ∧
      2*g.eval 0*v = (6*s^2*g.eval 0-s^3*g.coeff 1)*w := by
  have hp := h.tie.first
  have hq := h.tie.second
  have hh := h.form
  obtain ⟨u,w,_,hw,hm⟩ := marks D hh h.unit h.jn
  have ha : (border (stretch 33 P)).natDegree = 33 := hh.da
  have he := hh.eqn
  push_cast at he
  obtain ⟨k,c,hk,hc⟩ := variation_shape he (next_jac hp hq h.equation) (by omega)
    (hh.first 0 (by decide) (by decide)) (by rw [ha];exact next_degree (m := 33) hp)
    (X_pow_dvd_iff.mpr (by
      intro j hj
      rw [next_row (m := 33) hp]
      exact entry_zoom_zero _ (by decide : 0 < 4) (by interval_cases j <;> decide)))
    (by rw [next_row (m := 44) hq];exact entry_zoom_zero _ (by decide : 0 < 4) (by decide))
  have hr := read_parameter hc hh.leadA h.unit
    (read_top (g := g) hp (by rw [h.first,h.factor]))
  have ht := variation he (by omega) hk hc hw (test_amplitude hp hq hv rfl rfl ha)
  refine ⟨w,hm.fourth,?_⟩
  apply mul_left_cancel₀ (mul_ne_zero (show (3:K) ≠ 0 by norm_num)
    (mul_ne_zero (show (4:K) ≠ 0 by norm_num) h.jn))
  linear_combination 2*g.eval 0*ht+s^3*w*hr

end Local

end J2.Eleven372
