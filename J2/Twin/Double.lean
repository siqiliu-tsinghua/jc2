module

public import J2.Twin.Delay
public import J2.OneSeventyFive.Doubles

/-! # A linear test separates the double roots from every opposite column -/

@[expose] public section
noncomputable section
namespace J2.Twin
open MvPolynomial Poles Residue

variable {K : Type*} [Field K] {P Q U V T G : Plane K} {f g : Polynomial K} {α t z J v : K}

def linear (t : K) : Plane K := y K+1-C t*x K

theorem linear_bound (t : K) : Bound (dir 1 1) (linear t) (↑(1:ℕ)) := by
  have hc : Bound (dir 1 1) (1 : Plane K) 0 := by simpa using bound_C (dir 1 1) (1:K)
  exact ((bound_y _ _).add (hc.mono (by decide))).sub ((bound_x _ _).C_mul _)

def linearL (t : K) : Plane K := 1+x K*(y K-C t)

theorem linear_zoom (t : K) : zoom 1 1 (linear t) = x K^0*linearL t := by
  simp [linear,zoom,linearL]; ring

theorem Side.anchor (h : Side P Q f J 5 4) :
    ∃ w, ∀ z, f.rootMultiplicity z = 3 → z = w := by
  by_cases ht : ∃ w, f.rootMultiplicity w = 3
  · obtain ⟨w,hw⟩ := ht
    refine ⟨w,fun z hz => by_contradiction fun hn => ?_⟩
    have := Cover.two_orders h.monic.ne_zero hn
    rw [h.degree] at this
    omega
  push Not at ht
  exact ⟨0,fun z hz => absurd hz (ht z)⟩

variable [CharZero K] [IsAlgClosed K]

theorem Side.before_six {i : ℕ} (h : Side P Q f J 5 4)
    (hc : ∀ z, f.rootMultiplicity z ≤ 3)
    (hv : Moment P Q G i v) (hi : i < 6) : v = 0 := by
  apply h.silent hv (by omega)
  intro z hz
  have := hc z
  rcases (show f.rootMultiplicity z = 1 ∨ f.rootMultiplicity z = 2 ∨ f.rootMultiplicity z = 3
    by omega) with h₁|h₂|h₃
  · rw [h₁]; exact h.light (by decide) (by omega) (by omega) _ _
  · rw [h₂]; exact h.double_delay h₂ (by omega) _
  · rw [h₃]
    exact h.delay h₃ (by decide) (by decide +kernel) (by decide : Nat.Coprime 3 2)
      (by decide) (by omega) (by decide) _

theorem Side.zero_six (h : Side P Q f J 5 4) (hc : ∀ z, f.rootMultiplicity z ≤ 3)
    (hv : Moment P Q G 6 v) (hg : ∀ z, f.rootMultiplicity z = 3 → (border G).eval z = 0) :
    v = 0 := by
  apply h.silent hv (by decide)
  intro z hz
  have := hc z
  rcases (show f.rootMultiplicity z = 1 ∨ f.rootMultiplicity z = 2 ∨ f.rootMultiplicity z = 3
    by omega) with h₁|h₂|h₃
  · rw [h₁]; exact h.light (by decide) (by decide) (by decide) _ _
  · rw [h₂]; exact h.double_delay h₂ (by decide) _
  · rw [h₃]; exact h.late h₃ (hg z h₃)

theorem Side.double (h : Side P Q f J 5 4) (hc : ∃ S, Clock 4 5 f S 1)
    (hz : f.rootMultiplicity 0 = 1) (ht : f.rootMultiplicity t = 2)
    (hv : Moment P Q G 7 0) (hg : border G = 1) : False := by
  obtain ⟨B,R,hh,hr⟩ := hv
  apply OneSeventyFive.obstruction h.monic h.degree hc hz ht
  intro xs hx h₁ h₂
  have hz := (Polynomial.rootMultiplicity_pos h.monic.ne_zero).mp (show 0 < f.rootMultiplicity 0 by
    rw [hz]; decide)
  obtain ⟨w,hw,hv⟩ := hh.gather (h.denominator hh) h.monic h.degree hz
    (by decide) (by decide : 7 < 128) hx (by intro z h; rw [h₁ z h]; decide) (by
      intro z hp hn
      have := h₂ z hn
      rw [show f.rootMultiplicity z = 1 by omega]
      exact h.light (by decide) (by decide) (by decide) _ _)
  refine ⟨-(3*J)/9,w,by norm_num [h.jn],hw.trans hr,?_⟩
  intro z hz'
  have ht' := hv z hz'
  rw [h₁ z hz'] at ht'
  apply (eq_div_iff (by norm_num : (9:K) ≠ 0)).mpr
  linear_combination h.double_law (h₁ z hz') (by rw [hg,Polynomial.eval_one]) ht'

theorem Front.double (h : Front P Q f J) (ht : f.rootMultiplicity t = 2)
    (hv : Moment (inner 10 P) (inner 15 Q) G 7 0) (hg : border G = 1) : False :=
  h.side.double h.clock h.zero ht hv hg

theorem Front.exclude_double (h : Front P Q f J) (hp : Level (dir 1 1) P 20)
    (hq : Level (dir 1 1) Q 30) (ht : f.rootMultiplicity t = 2) : False := by
  obtain ⟨U,V,T,g,α,u|u|u⟩ := h.away
  · obtain ⟨w,hw⟩ := u.side.anchor
    have he : test 1 1 (-1) α (zoom 1 1 T) (linear (α+w)) =
        x K^1*(y K-C w+x K*zoom 1 1 T) := by
      simp [test,linear]; ring
    obtain ⟨v,h₁,h₂⟩ := h.compare hp hq u (linear_bound _) (by decide) (linear_zoom _) he
      (j := 7) (l := 6) rfl rfl (by decide) (by decide)
    have hv := u.side.zero_six u.cap h₂ (by intro z hz; simp [hw z hz])
    exact h.double ht (hv ▸ h₁) (by simp [linearL])
  · have he : test 1 2 (-1) α (zoom 1 2 T) (linear α) =
        x K^1*(y K+x K^3*zoom 1 2 T) := by
      simp [test,linear]; ring
    obtain ⟨v,h₁,h₂⟩ := h.compare hp hq u (linear_bound _) (by decide) (linear_zoom _) he
      (j := 7) (l := 19) rfl rfl (by decide) (by decide)
    have hv := u.side.half u.cap h₂ (by decide)
    exact h.double ht (hv ▸ h₁) (by simp [linearL])
  · have he : test 7 4 (-1) α (zoom 7 4 T) (linear α) =
        x K^7*(y K+x K*zoom 7 4 T) := by
      simp [test,linear]; ring
    obtain ⟨v,h₁,h₂⟩ := h.compare hp hq u (linear_bound _) (by decide) (linear_zoom _) he
      (j := 7) (l := 3) rfl rfl (by decide) (by decide)
    have hv := u.side.quarter u.cap h₂ (by decide)
    exact h.double ht (hv ▸ h₁) (by simp [linearL])

theorem exclude2 {H W : Plane K} {l : ℕ}
    (h : Branch P Q H z 60 2 3 20 5 5 1 5 4 2)
    (s : PositiveSide P Q W 2 3 60 50 10 20 5 6 1 l 10 5) : False := by
  obtain ⟨_,_,_,_,g,hp,hq,ht⟩ := input h s
  exact g.exclude_double hp hq ht

end J2.Twin
