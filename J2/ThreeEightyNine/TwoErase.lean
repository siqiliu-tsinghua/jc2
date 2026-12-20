module

public import J2.ThreeEightyNine.EightSixth
public import J2.ThreeEightyNine.FiveZeros

/-! # Removing the free constant from the exterior quadratic -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Eights
open Polynomial Poles Residue Minors Hankel

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J : K} {f : K[X]} {T : ℕ → Plane K} {p n : ℕ} {F L W D : K[X]} {c z : K} {Z H : K[X]} {b t u : K}

namespace Twin

omit [CharZero K] [IsAlgClosed K] in
theorem span {μ : K[X] →ₗ[K] K} {d : ℕ} (h : ∀ i < d, μ ((X-C z)^i) = 0)
    (hd : H.natDegree < d) : μ H = 0 := by
  rw [H.as_sum_range_C_mul_X_pow' hd,map_sum]
  exact Finset.sum_eq_zero (fun i hi => by
    rw [← smul_eq_C_mul,map_smul,Five.unshift h i (Finset.mem_range.mp hi),smul_zero])

/-- The six first-order tests for the functional λ(G) = μ₁(F² H G). -/
structure SixTests (μ : K[X] →ₗ[K] K) (F H Z : K[X]) : Prop where
  one : μ 1 = 0
  first : μ Z = 0
  mixed : μ (Z*H) = 0
  square : μ (Z^2*H) = 0
  both : μ (Z^2*H^2) = 0
  last : μ (Z^2*H^2*F) = 0
  denom : ∀ G, μ (F^2*G) = 0

namespace SixTests

variable {μ : K[X] →ₗ[K] K}

omit [CharZero K] [IsAlgClosed K] in
theorem erase (h : SixTests μ F H Z) (he : F = Z*H+C t*Z+C u) (ht : t ≠ 0) :
    μ F = 0 ∧ μ (F*Z) = 0 ∧ μ (F*Z^2) = 0 := by
  have sc (a : K) (B : K[X]) : μ (C a*B) = a * μ B := by
    rw [← smul_eq_C_mul,map_smul,smul_eq_mul]
  have hc (a : K) : μ (C a) = 0 := by simpa [h.one] using sc a 1
  have hf : μ F = 0 := by rw [he,map_add,map_add,sc,h.first,h.mixed,hc]; ring
  have hz : μ (F*Z) = t*μ (Z^2) := by
    rw [show F*Z = Z^2*H+C t*Z^2+C u*Z by rw [he]; ring,
      map_add,map_add,sc,sc,h.first,h.square]; ring
  have hq : μ (Z^2) = 0 := by
    have h₂ := h.both
    rw [show Z^2*H^2 = F^2*1-C (2*t)*(F*Z)-C (2*u)*F+
        C (t^2)*Z^2+C (2*t*u)*Z+C (u^2) by rw [he]; simp only [map_mul,map_pow,map_ofNat]; ring] at h₂
    simp only [map_add,map_sub,sc,h.denom,hf,hz,h.first,hc] at h₂
    apply (mul_eq_zero.mp (show t^2*μ (Z^2) = 0 from ?_)).resolve_left (pow_ne_zero 2 ht)
    linear_combination -h₂
  rw [hq,mul_zero] at hz
  refine ⟨hf,hz,?_⟩
  have h₃ := h.last
  rw [show Z^2*H^2*F = F^2*(F-C (2*t)*Z-C (2*u))+
      C (t^2)*(F*Z^2)+C (2*t*u)*(F*Z)+C (u^2)*F by
      rw [he]; simp only [map_mul,map_pow,map_ofNat]; ring] at h₃
  simp only [map_add,sc,h.denom,hf,hz,mul_zero,add_zero,zero_add] at h₃
  exact (mul_eq_zero.mp h₃).resolve_left (pow_ne_zero 2 ht)

end SixTests

noncomputable def residue (T : ℕ → Plane K) (F H : K[X]) :=
  (row T 4).comp (LinearMap.mul K K[X] (F^2*H))

end Twin

theorem Three.erase (g : Three P Q R T f J p n) (h : Mother f F L W c)
    (he : F = (X-C b)*H+C t*(X-C b)+C u) (hd : H.natDegree = 2)
    (hs : Twin.SixTests (Twin.residue T F H) F H (X-C b)) :
    t = 0 := by
  by_contra ht
  obtain ⟨h₀,h₁,h₂⟩ := hs.erase he ht
  have hh : H = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (f:=fun i : group f 8 => i.val)
      Subtype.val_injective
    case hcard => rw [Fintype.card_coe,g.sites,hd]; decide
    intro i
    let z := i.val
    have hz : z ∈ group f 8 := i.property
    obtain ⟨D,hD,_⟩ := h.cut hz
    have hd' : D.natDegree < 3 := by
      have h' := h.three
      have hn : D ≠ 0 := fun he => h.cubic.ne_zero (by rw [hD,he,mul_zero])
      rw [hD,natDegree_mul (X_sub_C_ne_zero _) hn,natDegree_X_sub_C] at h'
      omega
    let μ := (Twin.residue T F H).comp (LinearMap.mul K K[X] F)
    have hm : ∀ j < 3, μ ((X-C b)^j) = 0 := by
      intro j hj
      change Twin.residue T F H (F*(X-C b)^j) = 0
      interval_cases j
      · simpa using h₀
      · simpa using h₁
      · exact h₂
    have hzero : row T 4 (F^2*H*(F*D)) = 0 := Twin.span (μ:=μ) (H:=D) hm hd'
    have hv := (g.polar h hz).1
    have hv' : (numer T F 1).eval z = row T 4 (F^3*D) := by
      unfold numer
      rw [show F^(1+3*1) = (X-C z)*(F^3*D) by
        rw [show 1+3*1 = 3+1 by decide,pow_succ,mul_left_comm,← hD],
        Moment.numerator_eval]
    rw [hv'] at hv
    obtain ⟨U,hU⟩ := dvd_iff_isRoot.mpr (show (H-C (H.eval z)).IsRoot z by simp)
    have ha : F^2*H*(F*D) = F^(1+3*1)*U+C (H.eval z)*(F^3*D) := by
      nth_rw 1 [show H = (X-C z)*U+C (H.eval z) from sub_eq_iff_eq_add.mp hU]
      rw [hD]
      ring
    rw [ha,map_add,g.full_denominator h (r:=1) (by decide),zero_add,
      ← smul_eq_C_mul,map_smul,smul_eq_mul] at hzero
    exact (mul_eq_zero.mp hzero).resolve_right hv
  rw [hh,natDegree_zero] at hd
  contradiction

/-- The second test of a cube with leading coefficient F² cannot vanish. -/
theorem Three.cube_test (g : Three P Q R T f J p n) (h : Mother f F L W c)
    (a b' : K[X]) (he : row T 5 ((F^2)^3) + row T 4 (3*(F^2)^2*a) +
        row T 3 (3*F^2*a^2+3*(F^2)^2*b') = 0) : False := by
  rw [show (F^2)^3 = F^6 by ring,
    show 3*(F^2)^2*a = F^(1+3*1)*(3*a) by ring,
    show 3*F^2*a^2+3*(F^2)^2*b' = F^(1+3*0)*(3*F*a^2+3*F^3*b') by ring,
    g.full_denominator h (r:=1) (by decide),
    g.full_denominator h (r:=0) (by decide),add_zero,add_zero] at he
  exact g.sixth h he

end J2.ThreeEightyNine.Eights
