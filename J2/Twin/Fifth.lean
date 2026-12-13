module

public import J2.Twin.Triple

/-! # The fifth-degree test for a triple branch -/

@[expose] public section
noncomputable section
namespace J2.Twin
open MvPolynomial Poles Residue
variable {K : Type*} [Field K] {P Q U V T G : Plane K} {f g : Polynomial K}
    {z w α J v : K}

def fifth (z δ t : K) : Plane K :=
  ((y K-C z*x K)*linear t-C δ*x K^2)^2*linear t

def fifthL (z δ t : K) : Plane K :=
  ((y K-C z)*linearL t-C δ*x K)^2*linearL t

theorem fifth_bound (z δ t : K) : Bound (dir 1 1) (fifth z δ t) (↑(5:ℕ)) :=
  ((((bound_y K (dir 1 1)).sub ((bound_x K (dir 1 1)).C_mul z)).mul
    (linear_bound t)).sub (((bound_x K (dir 1 1)).pow 2).C_mul δ) |>.pow 2).mul (linear_bound t)

theorem fifth_zoom (z δ t : K) : zoom 1 1 (fifth z δ t) = x K^2*fifthL z δ t := by
  rw [fifth,map_mul,map_pow,map_sub,map_mul,linear_zoom]
  simp [zoom,fifthL]; ring

theorem fifth_top (z δ t : K) (T : Plane K) :
    ∃ W, test 3 2 z δ T (fifthL z δ t) = x K^6*W ∧ border W = Polynomial.X^2 := by
  let σ := test 3 2 z δ T
  let Y := σ (y K)
  have hy : Y = C z+x K^3*y K+C δ*x K^2+x K^4*T := by simp [Y,σ,test]
  let A := σ (linearL t)
  have ha : A = 1+x K^2*(Y-C t) := by simp [A,Y,σ,linearL,test]
  let B := y K+x K*T+x K*(x K*y K+C δ+x K^2*T)*(Y-C t)
  have hb : σ ((y K-C z)*linearL t-C δ*x K) = x K^3*B := by
    rw [map_sub,map_mul,map_sub,map_mul]
    rw [show σ (x K) = x K^2 by simp [σ,test], show σ (C δ) = C δ by simp [σ,test],
      show σ (C z) = C z by simp [σ,test]]
    change (Y-C z)*A-C δ*x K^2 = _
    rw [ha]
    unfold B
    rw [hy]; ring
  refine ⟨B^2*A,?_,by simp [B,ha]⟩
  change σ _ = _
  rw [fifthL,map_mul,map_pow,hb,mul_pow,← pow_mul,mul_assoc]

theorem fifth_quarter (z δ α : K) (T : Plane K) :
    ∃ W, test 7 4 (-1) α T (fifth z δ α) = x K^21*W := by
  let σ := test 7 4 (-1) α T
  let A := y K+x K*T
  have ha : σ (linear α) = x K^7*A := by simp [A,σ,test,linear]; ring
  let B := σ (y K-C z*x K)
  have hb : σ ((y K-C z*x K)*linear α-C δ*x K^2) =
      x K^7*(B*A-C δ*x K) := by
    rw [map_sub,map_mul,ha,map_mul,map_pow,show σ (C δ) = C δ by simp [σ,test],
      show σ (x K) = x K^4 by simp [σ,test]]
    change B*(x K^7*A)-C δ*(x K^4)^2 = _
    ring
  refine ⟨(B*A-C δ*x K)^2*A,?_⟩
  change σ _ = _
  rw [fifth,map_mul,map_pow,hb,ha,mul_pow,mul_mul_mul_comm,← pow_mul,← pow_add]

theorem fifth_right (z δ α w : K) (T : Plane K) :
    ∃ W, test 1 1 (-1) α T (fifth z δ (α+w)) = x K^3*W ∧
      ∀ β : K, ∀ S : Plane K, x K^6 ∣ test 3 2 w β S W := by
  let σ := test 1 1 (-1) α T
  let A := y K-C w+x K*T
  have ha : σ (linear (α+w)) = x K*A := by simp [A,σ,test,linear]; ring
  let B := σ (y K-C z*x K)
  have hb : σ ((y K-C z*x K)*linear (α+w)-C δ*x K^2) =
      x K*(B*A-C δ*x K) := by
    rw [map_sub,map_mul,ha,map_mul,map_pow,show σ (C δ) = C δ by simp [σ,test],
      show σ (x K) = x K^1 by simp [σ,test]]
    change B*(x K*A)-C δ*(x K^1)^2 = _
    ring
  refine ⟨(B*A-C δ*x K)^2*A,?_,?_⟩
  · change σ _ = _
    rw [fifth,map_mul,map_pow,hb,ha,mul_pow,mul_mul_mul_comm]
    ring
  intro β S
  let φ := test 3 2 w β S
  have hd : x K^2 ∣ φ A := by
    refine ⟨x K*y K + C β + x K^2*S + φ T,?_⟩
    simp [φ,A,test]; ring
  change x K^6 ∣ φ _
  rw [map_mul,map_pow,map_sub,map_mul,map_mul]
  have hs : x K^2 ∣ φ B*φ A-φ (C δ)*φ (x K) :=
    dvd_sub (dvd_mul_of_dvd_right hd _) (by rw [show φ (x K) = x K^2 by simp [φ,test]]; exact dvd_mul_left _ _)
  simpa only [← pow_mul,← pow_add] using mul_dvd_mul (pow_dvd_pow_of_dvd hs 2) hd

variable [CharZero K] [IsAlgClosed K]

theorem Side.zero_eight (h : Side P Q f J 5 4) (hw : f.rootMultiplicity w = 3)
    (ho : ∀ t, t ≠ w → f.rootMultiplicity t ≤ 1) (hv : Moment P Q G 8 v)
    (hg : ∀ β : K, ∀ S : Plane K, x K^6 ∣ test 3 2 w β S G) : v = 0 := by
  obtain ⟨U,V,path,_,t⟩ := (h.chart hw (by decide)).forced (by decide +kernel)
    (by decide : Nat.Coprime 3 2) (by decide)
  obtain ⟨α,T,ht⟩ := path.carry
  have hc := h.focus hw (by decide) (by decide) hv (by decide) (by
    intro z hz hz'
    have := ho z hz
    rw [show f.rootMultiplicity z = 1 by omega]
    exact h.light (by decide) (by decide) (by decide) _ _)
  exact ht.early hc (by decide) t.ap t.bp t.first t.second (hg _ _) (by decide) (by decide)

theorem Front.quarter (h : Front P Q f J) (hp : Level (dir 1 1) P 20) (hq : Level (dir 1 1) Q 30)
    (hz : f.rootMultiplicity z = 3) (u : Away P Q U V T g α J 7 4 5 13 1) : False := by
  obtain ⟨δ,hd⟩ := h.side.strong hz (h.triple_others hz)
  obtain ⟨W,hW⟩ := fifth_quarter z δ α (zoom 7 4 T)
  obtain ⟨v,h₁,h₂⟩ := h.compare hp hq u (fifth_bound _ _ _) (by decide) (fifth_zoom _ _ _) hW
    (j := 9) (l := 5) rfl rfl (by decide) (by decide)
  exact hd _ _ h₁ (fifth_top _ _ _) (u.side.quarter u.cap h₂ (by decide))

theorem Front.both (h : Front P Q f J) (hp : Level (dir 1 1) P 20) (hq : Level (dir 1 1) Q 30)
    (hz : f.rootMultiplicity z = 3) (u : Away P Q U V T g α J 1 1 5 4 3) :
    ∃ w p, w ≠ p ∧ g.rootMultiplicity w = 3 ∧ g.rootMultiplicity p = 2 ∧
      amplitude f 3 z^3 = amplitude g 3 w^3 := by
  obtain ⟨w,hw,he⟩ := h.integral hp hq hz u
  by_cases ho : ∀ t, t ≠ w → g.rootMultiplicity t ≤ 1
  · obtain ⟨δ,hd⟩ := h.side.strong hz (h.triple_others hz)
    obtain ⟨W,hW,hg⟩ := fifth_right z δ α w (zoom 1 1 T)
    obtain ⟨v,h₁,h₂⟩ := h.compare hp hq u (fifth_bound _ _ _) (by decide) (fifth_zoom _ _ _) hW
      (j := 9) (l := 8) rfl rfl (by decide) (by decide)
    exact absurd (u.side.zero_eight hw ho h₂ hg) (hd _ _ h₁ (fifth_top _ _ _))
  push Not at ho
  obtain ⟨p,hp,ht⟩ := ho
  have := Cover.two_orders u.side.monic.ne_zero hp
  rw [u.side.degree] at this
  exact ⟨w,p,hp.symm,hw,by omega,he⟩

end J2.Twin
