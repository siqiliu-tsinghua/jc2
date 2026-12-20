module

public import J2.FourHundred.AxisWeight

/-! # Three gaps in rational functions of the finite axis polynomials -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.Axis
open Polynomial Residue Poles

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {z J v : K}
    {f p q : K[X]} {m n i j N a b : ℕ}

structure Gaps (p q : K[X]) : Prop where
  dp : p.natDegree = 9
  dq : q.natDegree = 15
  down : Gap 15 q (p^2)
  up : Gap 9 p q
  square : Gap 18 (p^2) (q^2)

theorem level_pow (h : Level (dir 1 3) P m) (n : ℕ) :
    Level (dir 1 3) (P^n) (n*m) := by
  unfold Level
  rw [Nat.cast_mul,mul_assoc]
  exact h.pow n

namespace WeightData
variable (g : WeightData P Q G z J p q)
include g

theorem moment [IsAlgClosed K]
    (hU : Level (dir 1 3) U (m*10)) (hV : Level (dir 1 3) V (n*10))
    (hu : border U = pair z^m) (hm : 0 < m)
    (u : Bound (inward 10 1) (translateY p U) (-(10*↑(m*3:ℕ))))
    (w : Bound (inward 10 1) (translateY p V) (-(10*↑(n*3:ℕ))))
    (u' : Bound (inward 21 5) (translateY q U) (-(21*↑(m*7:ℕ))))
    (w' : Bound (inward 21 5) (translateY q V) (-(21*↑(n*7:ℕ))))
    (hi : (2+n*10)*3 < i+(m*10-1)*3) (hN : i < 512)
    (hl : i+10*(m*3-1) = 10*(n*3)) (h₁ : 10*(m*3)+(10*(n*3)+0+1) ≤ 512)
    (hh : 5*i+21*(m*7-1) < 21*(n*7)+42) (h₂ : 21*(m*7)+(21*(n*7)+42) ≤ 5*512) :
    Gap (m*3) (initialCol (translateY p U) 10 1 (m*3)) (initialCol (translateY p V) 10 1 (n*3)) := by
  obtain ⟨v,hv,hw⟩ := g.separate g.low g.high hU hV hu hm (level_pow g.level 2) hi hN
  have hx : x K^42 ∣ zoom 21 5 (translateY q (G^2)) := by
    rw [map_pow,map_pow,show 42 = 21*2 from rfl,pow_mul]
    exact pow_dvd_pow_of_dvd g.deep 2
  have hz := earlier hw (by omega) (by decide : 0 < 21) (by decide : 0 < 5) u' w' hx hh h₂
  rw [neg_eq_zero.mp hz] at hv
  have he : border (translateY p U) = pair z^m := (translateY_border g.low _).trans hu
  have hd := (Double.Column.starts he g.monic.ne_zero g.mark).column_degree
    (by decide : 0 < 10) (by decide : 0 < 1) u
  apply read hv (by omega) (by decide : 0 < 10) (by decide : 0 < 1) u w
    (d := 0) (W := zoom 10 1 (translateY p (G^2))) (t := ((border G).eval 0)^2)
    (by simp) _ (pow_ne_zero 2 g.unit) (by simpa using hl) h₁ hd
  rw [zoom_border (by decide) (by decide),translateY_border g.low,map_pow,eval_pow]

theorem gaps [IsAlgClosed K] :
    Gaps (initialCol (translateY p P) 10 1 9) (initialCol (translateY p Q) 10 1 15) := by
  have h := g.toFace.move g.low
  have hp := g.lightP
  have hq := g.lightQ
  have hd := (Double.Column.starts h.first h.monic.ne_zero g.mark).column_degree
    (by decide : 0 < 10) (by decide : 0 < 1) hp
  have he := (Double.Column.starts h.second h.monic.ne_zero g.mark).column_degree
    (by decide : 0 < 10) (by decide : 0 < 1) hq
  have hu := g.heavy.first
  have hv := g.heavy.second
  have hP := level_pow g.upperP 2
  have hQ := level_pow g.upperQ 2
  have hm : border (P^2) = pair z^6 := by rw [map_pow,g.first,← pow_mul]
  have hd₂ := Bound.initial_power (m := 9) (a := 10) (b := 1) hp 2
  have he₂ := Bound.initial_power (m := 15) (a := 10) (b := 1) hq 2
  refine ⟨hd,he,?_,?_,?_⟩
  · rw [← hd₂,← map_pow]
    exact g.moment (m := 5) (n := 6) (i := 40) g.upperQ hP g.second (by decide) hq
      (by rw [map_pow]; exact hp.pow 2) hv (by rw [map_pow]; exact hu.pow 2)
      (by decide) (by decide) rfl (by decide) (by decide) (by decide)
  · exact g.moment (m := 3) (n := 5) (i := 70) g.upperP g.upperQ g.first (by decide) hp hq hu hv
      (by decide) (by decide) rfl (by decide) (by decide) (by decide)
  · rw [← hd₂,← he₂,← map_pow,← map_pow]
    exact g.moment (m := 6) (n := 10) (i := 130) hP hQ hm (by decide)
      (by rw [map_pow]; exact hp.pow 2) (by rw [map_pow]; exact hq.pow 2)
      (by rw [map_pow]; exact hu.pow 2) (by rw [map_pow]; exact hv.pow 2)
      (by decide) (by decide) rfl (by decide) (by decide) (by decide)

end WeightData

end J2.FourHundred.Axis
