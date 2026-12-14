module

public import J2.TwoFiftyTwo.SevenPair.Parent
public import J2.Path.SideSeries
public import J2.Twin.Input

/-! # Normalize the intermediate edge while retaining the ramified child face -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyTwo.SevenPair
open MvPolynomial Poles

variable {K : Type*} [Field K] {P Q H L : Plane K} {z : K}

theorem scale_pair {p w : K} (h : col L = pair p w 7) (a b : K) (r : ℕ) :
    Polynomial.C a * (Polynomial.C b * col L ^ r) = pair (a*(b*p^r)) w (7*r) := by
  rw [h,pair,pair,mul_pow,mul_pow,← pow_mul,← pow_mul,map_mul,map_mul,map_pow,mul_assoc,mul_assoc]

variable [CharZero K] [IsAlgClosed K]

theorem input (g : Branch P Q H z 84 2 3 21 7 7 2 7 5 2)
    (s : PositiveSide P Q L 2 3 84 70 14 21 7 7 1 7 28 6) :
    ∃ A B p q w J J', Parent A B p q w J ∧ Level (dir 1 8) A 28 ∧
      Bound (inward 7 2) A (-98) ∧ Bound (inward 7 2) B (-147) ∧
      Face 2 3 7 5 7 (reindex (inward 7 2) (-98) 1 A) (reindex (inward 7 2) (-147) 1 B)
        (GD.unitLeading (col H)) J' := by
  obtain ⟨a,b,J',ha,hb,ht⟩ := Cover.face_coordinates g
  obtain ⟨c,d,hc,hd,he,hf⟩ := s.powers
  obtain ⟨J,hj,hJ⟩ := g.minimal.keller
  have ho (β : K) : 7 ∣ (col L).rootMultiplicity β :=
    g.inherit_step.order (later_mixed (by decide) (by decide : 1*7 < 7*2)) s.first
      he hc s.nz (μ := fun F => ((col F).rootMultiplicity β:ℤ)) (Opposite.scales_col β) rfl
  obtain ⟨p,w,hp,hw,hL⟩ := Twin.two_equal (by decide : 0 < 7) s.col_ne s.col_degree s.col_zero ho
  have hu : Bound (mixed 7 1) P (↑(56:ℕ)) := s.first.bound
  have hv : Bound (mixed 7 1) Q (↑(84:ℕ)) := s.second.bound
  obtain ⟨h₁,h₂⟩ := hu.parent_gap a (d := 7) (m := 14) g.leading_left.bound rfl rfl
  obtain ⟨h₃,h₄⟩ := hv.parent_gap b (d := 7) (m := 21) g.leading_right.bound rfl rfl
  have htop := hu.column
  rw [g.degrees.left] at htop
  refine ⟨C a*reindex (mixed 7 1) (↑(56:ℕ)) 1 P,C b*reindex (mixed 7 1) (↑(84:ℕ)) 1 Q,
    _,_,_,_,J',parent (mul_ne_zero ha (mul_ne_zero hc (pow_ne_zero 2 hp)))
    (mul_ne_zero hb (mul_ne_zero hd (pow_ne_zero 3 hp))) hw
    (mul_ne_zero (mul_ne_zero ha hb) (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) hj))
    ?_ ?_ ?_,htop.C_mul a,h₁,h₃,?_⟩
  · rw [map_mul,border_C,hu.border_reindex]
    change Polynomial.C a * col (face (mixed 7 1) (↑(56:ℕ)) P) = _
    rw [show face (mixed 7 1) (↑(56:ℕ)) P = _ from he,map_mul,col_C,map_pow]
    exact scale_pair hL a c 2
  · rw [map_mul,border_C,hv.border_reindex]
    change Polynomial.C b * col (face (mixed 7 1) (↑(84:ℕ)) Q) = _
    rw [show face (mixed 7 1) (↑(84:ℕ)) Q = _ from hf,map_mul,col_C,map_pow]
    exact scale_pair hL b d 3
  · have hs : localJac 56 84 (reindex (mixed 7 1) 56 1 P) (reindex (mixed 7 1) 84 1 Q) =
        C (-1*J)*x K^134 := by simpa using column_source hu hv hJ
    rw [localJac_scale,map_mul C (a*b) (-1*J),mul_assoc]
    exact congrArg (C (a*b) * ·) hs
  · rw [← h₂,← h₄] at ht
    exact ht

end J2.TwoFiftyTwo.SevenPair
