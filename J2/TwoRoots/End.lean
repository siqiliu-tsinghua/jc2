module

public import J2.TwoRoots.Input
public import J2.TwoRoots.Original

/-! # Direct 4/3 terminals with two left roots (§2.4)

The degree bound on the linear coefficient gives the first variation
without adjoining either root to the function field.
-/

@[expose] public section
noncomputable section
namespace J2.TwoRoots

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q H : Plane K} {z : K} {g M D k q : ℕ}

theorem contradiction_of_band {s : Coords K} {F G : Plane K} {J : K}
    (h : Branch P Q H z g 2 3 M D 4 1 D 3 k)
    (hd : D+1 = 4*q) (hk : k+1 = 3*q)
    (hJ : J ≠ 0) (hF : F = s.pulled (2*D) P) (hG : G = s.pulled (3*D) Q)
    (hf : Band F (2*D) (2*k)) (hg' : Band G (3*D) (3*k))
    (hj : jac (rev (2*D) F) (rev (3*D) G) = MvPolynomial.C J*x K^1) : False := by
  have h₁ : 2*D = 2*q+2*k := by omega
  have h₂ : 3*D = 3*q+3*k := by omega
  have h₃ : 3*(2*q) = 2*k+2 := by omega
  have h₄ : 3*(3*q) = 3*k+3 := by omega
  have hp := (s.tilt_bounds hf h₁ h₃).1
  have hq := (s.tilt_bounds hg' h₂ h₄).1
  have he := s.finish_jac hp hq (s.tilt_jac hj)
  have hr := s.returns h.leading_left.bound hF hf.high hp
  have ht := s.returns h.leading_right.bound hG hg'.high hq
  obtain ⟨d,hv⟩ := s.V0
  obtain ⟨hu,hu',hw⟩ := original h hd hk
  obtain ⟨hx,hy⟩ := hr.degrees s.W0 hv s.V1 hu hu' hw
  have ha := s.degree hf h₁ h₃
  exact impossible (hr.bound s.W0 hv) (ht.bound s.W0 hv) (by omega)
    (s.constant _ (by decide)) (s.constant _ (by decide)) (by omega) hx (s.linear _)
    (mul_ne_zero (neg_ne_zero.mpr hJ) s.tn) s.an he

theorem exclude (h : Branch P Q H z g 2 3 M D 4 1 D 3 k)
    (hd : D+1 = 4*q) (hk : k+1 = 3*q) (hg : g = 4*D)
    (hs : Step D) (hc : Sieve.children 2 3 D 3 k (Sieve.survives 2 3 k) = false) : False := by
  obtain ⟨s,F,G,J,hJ,hF,hG,hf,hg',hj⟩ := input h hd hk hg hs hc
  exact contradiction_of_band h hd hk hJ hF hG hf hg' hj

theorem exclude_132 (h : Branch P Q H z 44 2 3 33 11 4 1 11 3 8) : False :=
  exclude h (q := 3) rfl rfl rfl (by norm_num [Step]; intros; omega) (by decide +kernel)

end J2.TwoRoots
