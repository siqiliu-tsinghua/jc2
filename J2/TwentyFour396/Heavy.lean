module

public import J2.TwentyFour396.Descent
import J2.Poles.Five
import J2.Poles.NestedSplit

/-! # Weight at the sevenfold site of the normalized pair -/

@[expose] public section
noncomputable section
namespace J2.TwentyFour396
open MvPolynomial Residue Poles Cluster Opposite

variable {K : Type*} [Field K] [CharZero K] {P Q H : Plane K} {f L : Polynomial K}
    {a w α γ z J J' β : K} {r : ℕ}

theorem Span.seven (g : Span P r) (ha : a ≠ 0) (hz : z ≠ 0) (hz3 : z^3 = a)
    (hp : Bound heavy (center z (lifted α r P)) (-(7*(r:ℤ)))) (w h D : K) :
    Bound heavy (panel a h D (normal α a w r) r P) (-(7*(r:ℤ))) := by
  let Z := y K+C z
  let T := x K*Z
  have hx : Bound heavy (x K) (-3) := bound_x K heavy
  have hy : Bound heavy (y K) (-1) := bound_y K heavy
  have hw : Bound heavy Z 0 := (hy.mono (by decide)).add (bound_C _ _)
  have ht : Bound heavy T (-3) := hx.mul hw
  refine g.down ha hz hw ?_ (V := undo a h D T Z) ?_
    (show a⁻¹*3*z^2 ≠ 0 from mul_ne_zero (mul_ne_zero
      (inv_ne_zero ha) (by norm_num)) (pow_ne_zero _ hz)) hp w h D _ rfl
  · rw [show x K*Z-C z*x K = x K*y K by unfold Z; ring]
    exact hx.mul hy
  · have hc : (C a⁻¹ : Plane K)*C z^3 = 1 := by
      rw [← map_pow,← map_mul,hz3,inv_mul_cancel₀ ha,map_one]
    rw [show undo a h D (x K*Z) Z-C (a⁻¹*3*z^2)*y K =
        C a⁻¹*(y K^3+C (3*z)*y K^2)+C h*T+C D*T^2 by
      simp only [undo,map_mul,map_pow,map_ofNat,T,Z]
      linear_combination hc]
    exact (((((hy.pow 3).mono (by decide : (3:ℤ)*(-1) ≤ -2)).add
      ((hy.pow 2).C_mul _)).C_mul _).add ((ht.C_mul _).mono (by decide))).add
        (((ht.pow 2).C_mul _).mono (by decide))

theorem face_seven [IsAlgClosed K] (g : Face 3 4 3 5 24 P Q f J)
    (o : Orbits f L 3 0) (ha : a ≠ 0) (hr : L.rootMultiplicity a = 7) :
    ∃ z : K, z ≠ 0 ∧ z^3 = a ∧ Bound heavy (center z P) (-21) ∧
      Bound heavy (center z Q) (-28) := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq a (by decide : 0 < 3)
  have hn : z ≠ 0 := by rintro rfl; simp [← hz] at ha
  have ho : f.rootMultiplicity z = 7 := by rw [o.order hn,hz,hr]
  have u := g.chart ho (by decide)
  obtain ⟨_,_,path,_,t⟩ := u.forced (a := 1) (b := 3) (by decide +kernel) (by decide) rfl
  obtain ⟨rfl,rfl⟩ := path.trivial u (by decide)
  exact ⟨z,hn,hz,t.first,t.second⟩

theorem prepared_layers [IsAlgClosed K]
    (g : Face 3 4 3 5 24 (lifted α 3 P) (lifted γ 4 Q) f J')
    (o : Orbits f L 3 0) (ha : a ≠ 0) (hw : w ≠ 1)
    (hf : f = pair a w) (hr : L.rootMultiplicity a = 7)
    (hp : Span P 3) (hq : Span Q 4)
    (hα : α ≠ 0) (hγ : γ ≠ 0) (hn : J ≠ 0)
    (he : localJac 27 36 P Q = C J*x K^61) (h D : K) :
    let U := panel a h D (normal α a w 3) 3 P
    let V := panel a h D (normal γ a w 4) 4 Q
    Bound heavy U (-21) ∧ border U = Polynomial.X^21*joint (1-w)⁻¹^3 ∧
      ∃ k, Layers (coeffX (scaled 3 U)) (coeffX (scaled 4 V)) (1-w)⁻¹ h k := by
  obtain ⟨z,hz,hz3,hu,hv⟩ := face_seven g o ha hr
  have hx := hp.seven ha hz hz3 hu w h D
  have hy := hq.seven ha hz hz3 hv w h D
  have ht := hp.panel_border (g.first.trans (by rw [hf])) ha hw h D
  have hs := hq.panel_border (g.second.trans (by rw [hf])) ha hw h D
  let μ := normal α a w 3
  let ν := normal γ a w 4
  let k := -(J*a^2*μ*ν)/2
  have hk : k ≠ 0 := div_ne_zero (neg_ne_zero.mpr (mul_ne_zero
    (mul_ne_zero (mul_ne_zero hn (pow_ne_zero _ ha)) (normal_ne hα ha hw 3))
    (normal_ne hγ ha hw 4))) (by norm_num)
  refine ⟨hx,ht,k,read_layers (D := D) hx hy ht hs hk ?_⟩
  rw [show -(2*k) = J*a^2*μ*ν by unfold k; ring]
  exact panel_source hp hq he a h D μ ν

omit [CharZero K] in
theorem Stage.slid (g : Stage P Q H f L J β) (b : K) :
    localJac 27 36 (center β (slide b P)) (center β (slide b Q)) = C J*x K^61 :=
  (g.toFace.shear b (i := 1) (by decide)).centered β

end J2.TwentyFour396
